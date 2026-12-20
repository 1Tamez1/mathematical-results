import Channel.MarkSignal
import Channel.Guard

/-! Legal codes using only a finite tag for common survivors. The table
selects a representative among certified inputs only. There is no assumed
knowledge of a transition pattern, a shift bit or an erased position. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n k m S B M j s : ℕ} {h : Bank S (k+m)}
  {x y : Vec (k+m)} {δ L t ε : ℝ}

def wire (n B : ℕ) (δ L : ℝ) (h : Bank S (k+m)) (x : Vec (k+m)) :=
  signal n B δ L h (guard n x)

def tag (n : ℕ) (T : Selector k j s M) (h : Bank S (k+m)) (x : Vec (k+m)) :=
  T.tag (erased n k h (guard n x))

def bad (n k j : ℕ) (h : Bank S (k+m)) := {x : Vec (k+m) |
  j ≤ (busy n k h (guard n x)).card}

lemma bad_borel (n k j : ℕ) (h : Bank S (k+m)) : MeasurableSet (bad n k j h) :=
  guard_borel n _ (busy_borel n k j h)

lemma tag_borel (n : ℕ) (T : Selector k j s M) (h : Bank S (k+m)) :
    Measurable (tag n T h) := by
  refine from_signature ((ticks_borel n (k*S)).comp (guard_borel n _)) ?_
  intro x y he
  have t (i) : tick n (k*S) (guard n x i) = tick n (k*S) (guard n y i) := congrFun he i
  simp only [tag,erased,t]

def fits (n B : ℕ) (δ L : ℝ) (T : Selector k j s M) (h : Bank S (k+m))
    (p : Fin M) (q : Fin k → ℤ) (x : Vec (k+m)) : Prop :=
  Cube x ∧ x ∉ bad n k j h ∧ tag n T h x = p ∧
    ∃ y, Within δ (wire n B δ L h x) y ∧ reading δ y = q

def table (n B : ℕ) (δ L : ℝ) (T : Selector k j s M) (h : Bank S (k+m))
    (p : Fin M) (q : Fin k → ℤ) : Vec (k+m) :=
  if v : ∃ x, fits n B δ L T h p q x then Classical.choose v else 0

variable (d : 0 < δ) (b : Budget n k B S (step m δ) L)

def device (d : 0 < δ) (b : Budget n k B S (step m δ) L)
    (T : Selector k j s M) (h : Bank S (k+m)) : RealCode (k+m) k M L where
  analog := wire n B δ L h
  digital := tag n T h
  bounded := fun _ => bounded d b
  lip := fun _ _ z v => motion d b z (guard_motion n z v)
  decode p y := table n B δ L T h p (reading δ y)

include d b

lemma legal (T : Selector k j s M) (h : Bank S (k+m)) :
    Legal (device d b T h) :=
  ⟨tag_borel _ T h,table_borel δ (table n B δ L T h)⟩

theorem near (T : Selector k j s M) (p : 0 < s) (cap : (n+1)^m ≤ B^s)
    (q : 10 ≤ (n:ℝ)*ε) (v : Cube x) (w : Cube y)
    (a : x ∉ bad n k j h) (c : y ∉ bad n k j h)
    (e : tag n T h x = tag n T h y)
    (z : Similar (4*δ) (wire n B δ L h x) (wire n B δ L h y)) :
    Within ε x y := by
  have t := b.levels
  have g := guard_cube t v
  have f := guard_cube t w
  have h₁ := bins d b g f z T p cap (guard_bin t v) (guard_bin t w)
    (lt_of_not_ge a) (lt_of_not_ge c) e
  have h₂ := bins d b f g (h:=h) (fun i => (z i).symm) T p cap
    (guard_bin t w) (guard_bin t v) (lt_of_not_ge c) (lt_of_not_ge a) e.symm
  exact fun i => ⟨guard_dist t v w q i (h₁ i),guard_dist t w v q i (h₂ i)⟩

theorem success (T : Selector k j s M) (p : 0 < s) (cap : (n+1)^m ≤ B^s)
    (q : 10 ≤ (n:ℝ)*ε) (v : Cube x) (a : x ∉ bad n k j h) :
    (device d b T h).Good ε δ x := by
  intro z u
  have f : ∃ y, fits n B δ L T h (tag n T h x) (reading δ z) y := ⟨x,v,a,rfl,z,u,rfl⟩
  have g := Classical.choose_spec f
  obtain ⟨w,c,e,z',u',i⟩ := g
  have r : Within δ (wire n B δ L h x) z := u
  have t := near d b T p cap q v w a c e.symm (reading_matches d (by linarith) r u' i.symm)
  simp only [device,table,dif_pos f]
  exact t

end
end Channel.Minimal
