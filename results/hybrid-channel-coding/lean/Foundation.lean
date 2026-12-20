import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/- Verification executable, never imported into the proof library.
Use the imported environment only as a source of declarations. -/
open Lean

def ours (n : Name) : Bool := (`Channel).isPrefixOf n || (`Presentation).isPrefixOf n
def allowed := #[`propext,`Classical.choice,`Quot.sound]
def quotients := #[`Quot,`Quot.mk,`Quot.ind,`Quot.lift]

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/- The checks below fix both the names and the types of the three axioms.
Lean's Expr.eqv compares up to changes in bound variable names and
binder annotations. Universe parameters are checked separately. -/
def shape (n : Name) : List Name × Expr :=
  let u := mkLevelParam `u
  let prop := mkSort levelZero
  let b := mkBVar
  let bind := fun (t e : Expr) => mkForall .anonymous .default t e
  if n == `propext then
    ([],bind prop (bind prop (bind (mkApp2 (mkConst `Iff) (b 1) (b 0))
      (mkApp3 (mkConst `Eq [levelOne]) prop (b 2) (b 1)))))
  else if n == `Classical.choice then
    ([`u],bind (mkSort u) (bind (mkApp (mkConst `Nonempty [u]) (b 0)) (b 1)))
  else
    let r := bind (b 0) (bind (b 1) prop)
    let q := mkApp2 (mkConst `Quot [u]) (b 4) (b 3)
    let mk := mkApp2 (mkConst `Quot.mk [u]) (b 4) (b 3)
    let eq := mkApp3 (mkConst `Eq [u]) q (mkApp mk (b 2)) (mkApp mk (b 1))
    let body := bind (mkApp2 (b 2) (b 1) (b 0)) eq
    ([`u],bind (mkSort u) (bind r (bind (b 1) (bind (b 2) body))))

def kind (ci : ConstantInfo) : String := match ci with
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected inventory path")
  let out ← IO.FS.Handle.mk file .write
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Channel}] {} (trustLevel := 0)
  let mut localNames : NameSet := {}
  let mut todo : Array Name := #[]
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if ours mod then
      for n in data.constNames do
        let some ci := src.checked.get.find? n | throw (IO.userError s!"missing local declaration {n}")
        if ci.isUnsafe || ci.isPartial then
          unless n.toString.endsWith "._unsafe_rec" do throw (IO.userError s!"nonlogical root {n}")
          continue
        if ci.isAxiom then throw (IO.userError s!"local axiom {n}")
        localNames := localNames.insert n
        todo := todo.push n
  let locals := localNames.toList.length
  if locals == 0 then throw (IO.userError "no roots")
  say s!"LOCAL {locals}"
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut inds := 0
  let mut axs := 0
  let mut qs := 0
  let mut rs := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if all.contains n then continue
    let some ci := src.checked.get.find? n | throw (IO.userError s!"dependency absent {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"nonlogical dependency {n}")
    if ci.isAxiom then
      unless allowed.contains n do throw (IO.userError s!"unexpected axiom {n}")
      let (levels,ty) := shape n
      unless levels == ci.levelParams && ty == ci.type do throw (IO.userError s!"axiom schema mismatch {n}")
      say s!"AXIOM {n} {ci.type}"
      axs := axs + 1
    match ci with
    | .inductInfo v =>
      for z in v.all do todo := todo.push z
      inds := inds + 1
    | .recInfo _ => rs := rs + 1
    | .quotInfo _ =>
      unless quotients.contains n do throw (IO.userError s!"nonstandard quotient {n}")
      qs := qs + 1
    | _ => pure ()
    for dep in ci.getUsedConstantsAsSet do
      if !all.contains dep then todo := todo.push dep
    all := all.insert n ci
  say s!"CLOSURE {all.size} constants including {axs} axioms {qs} quotient entries {inds} inductives {rs} recursors"
  let mut names : NameSet := {}
  let mut order : Array (Name × Std.HashMap Name ConstantInfo) := #[]
  let mut first := true
  for mod in src.header.moduleNames, data in src.header.moduleData do
    let mut group : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames do
      if names.contains n then continue
      if let some ci := all[n]? then
        group := group.insert n ci
        names := names.insert n
    if group.isEmpty then continue
    if first || group.contains `Quot || group.contains `Eq || group.contains `Nat then
      say s!"KEY {mod} {group.size} Eq={group.contains `Eq} Quot={group.contains `Quot} Nat={group.contains `Nat}"
    first := false
    order := order.push (mod,group)
  if names.toList.length != all.size then throw (IO.userError "missing constants")
  say s!"GROUPS {order.size} contributing modules"
  let mut dst ← mkEmptyEnvironment 0
  unless dst.header.moduleNames.isEmpty && dst.constants.toList.isEmpty && dst.header.trustLevel == 0 do
    throw (IO.userError "nonempty kernel base")
  say "START zero modules zero constants trust level 0"
  -- The kernel generates the four quotient entries in one operation.
  let eqNames := #[`Eq,`Eq.refl]
  let mut eqBlock : Std.HashMap Name ConstantInfo := {}
  for n in eqNames do
    let some ci := all[n]? | throw (IO.userError s!"missing {n}")
    eqBlock := eqBlock.insert n ci
  dst ← dst.replay eqBlock
  match dst.addDeclCore 0 .quotDecl none with
  | .error e => throw (IO.userError (← (e.toMessageData {}).toString))
  | .ok next => dst := Environment.ofKernelEnv next.checked.get
  let mut count := 0
  let mut done := 0
  for (mod,batch) in order do
    let mut group := batch
    if batch.contains `Quot then
      for n in eqNames ++ quotients do
        unless batch.contains n do throw (IO.userError s!"missing primitive {n}")
        group := group.erase n
    try
      let next ← dst.replay group
      dst := Environment.ofKernelEnv next.checked.get
    catch err =>
      say s!"ERROR in {mod}, group {count+1}, after {done} entries"
      throw err
    for (n, ci) in batch do
      let some result := dst.checked.get.find? n | throw (IO.userError s!"missing after replay {n}")
      unless kind result == kind ci && result.type == ci.type && result.levelParams == ci.levelParams &&
          result.value? true == ci.value? true && result.isAxiom == ci.isAxiom do
        throw (IO.userError s!"type or term mismatch {n}")
      unless localNames.contains n == ours mod do throw (IO.userError s!"root origin mismatch {n}")
      out.putStrLn (String.intercalate "\t" [n.toString,mod.toString,kind ci])
    done := done + batch.size
    count := count+1
    if count ≤ 2 || count % 100 == 0 then say s!"CHECKED {count} groups {done} declarations through {mod}"
  out.flush
  for (n, ci) in dst.constants.toList do
    if all.contains n then continue
    unless kind ci == "rec" do throw (IO.userError s!"unexpected extra declaration {n}")
  let (_,u) := ((localNames.toList.forM CollectAxioms.collect).run dst).run {}
  for a in u.axioms do
    if !allowed.contains a then throw (IO.userError s!"unexpected final axiom {a}")
    say s!"VERIFIED AXIOM {a}"
  unless u.axioms.size == allowed.size && axs == allowed.size && qs == quotients.size do
    throw (IO.userError "unexpected primitive counts")
  unless dst.header.moduleNames.isEmpty && dst.header.trustLevel == 0 && done == all.size do
    throw (IO.userError "incomplete replay")
  say s!"FINISH {done} required, {dst.constants.toList.length} present including regenerated recursors"
  say s!"PASSED {locals} local {all.size-locals} external, zero imported declarations"
