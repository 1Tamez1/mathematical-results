import Constants.BlendInt

/-! A finite reverse table up to the exact dependency horizon.
The aggregate includes the reserve of the terminal path. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {a b c t y i : ℕ} {s : List ℕ}

def terminal (l : List Rule) : Table := fun j d => panel j 1 l d

lemma terminal_fair (s : Path C l) : Fair (terminal l) := by
  have v := back_valid (by decide : 1 ≤ 1) (fun i hi => (s i hi).1)
  constructor
  · intro j d e h;exact Nat.cast_le.mpr ((v j).mono h)
  intro j
  simp only [terminal,panel,(v j).first 0 (by decide),(v j).first 1 le_rfl]

def fullPrice (N C : ℕ) (l : List Rule) (s : List ℕ) (d : ℕ) :=
  totalPrice N C (fun j => priceFor (terminal l) s j d) + (reserve N C 1 l:ℝ)

lemma full_empty (N C : ℕ) (l : List Rule) (d : ℕ) :
    fullPrice N C l [] d = capacityCharge N C 1 d l := by
  unfold fullPrice capacityCharge reserve
  rw [levy_add (fun j => panel j 1 l d) (fun j => (back j 1 l).2),Nat.cast_add]
  exact congrArg (· + (levy N C fun j => (back j 1 l).2:ℝ))
    (total_cast N C fun j => panel j 1 l d)

lemma blend_add (u x y z : ℝ) : blend u x y + z = blend u (x+z) (y+z) := by
  unfold blend;ring

lemma full_next (N C : ℕ) (l : List Rule) (s : List ℕ) (a i : ℕ) :
    fullPrice N C l (a::s) i = rewind (percent a) (fullPrice N C l s) i := by
  simp only [fullPrice,priceFor,earlier,rewind,total_blend,blend_add]

def atIndex (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def written (t : ℕ) (f : ℕ → ℕ) := (List.range (t+1)).map f

lemma at_written (f : ℕ → ℕ) (h : i ≤ t) : atIndex (written t f) i = f i := by
  have p : i < (written t f).length := by simp [written];omega
  rw [atIndex,List.getElem?_eq_getElem p]
  simp [written]

def rerate (a t : ℕ) (v : List ℕ) :=
  written t fun i =>
    let d := max 1 i
    renew a d (atIndex v (d-1)) (atIndex v d) (atIndex v (d+1))

def costList (N C : ℕ) (l : List Rule) : List ℕ → ℕ → List ℕ
  | [], t => written t (fun d => capacityCharge N C 1 d l)
  | a::s, t => rerate a t (costList N C l s (t+1))

theorem cost_bound (N C : ℕ) (l : List Rule) (s : List ℕ) (ht : 1 ≤ t) (h : i ≤ t) :
    fullPrice N C l s i ≤ (atIndex (costList N C l s t) i:ℝ) := by
  induction s generalizing i t with
  | nil => rw [full_empty,costList,at_written _ h]
  | cons a s ih =>
    rw [full_next,costList,rerate,at_written _ h]
    let d := max 1 i
    have e : rewind (percent a) (fullPrice N C l s) i =
        rewind (percent a) (fullPrice N C l s) d := by
      rw [rewind_pos _ _ (le_max_left 1 i)];rfl
    rw [e]
    have g : 1 ≤ t+1 := by omega
    have ld : 1 ≤ d := le_max_left _ _
    have ud : d ≤ t := max_le ht h
    exact renew_ge a ld (ih g (by omega : d-1 ≤ t+1)) (ih g (by omega : d ≤ t+1))
      (ih g (by omega : d+1 ≤ t+1))

def admission (N C : ℕ) (l : List Rule) (s : List ℕ) (t : ℕ) :=
  atIndex (costList N C l s t) t

theorem admission_bound (p : Path C l) (ht : 1 ≤ t) (s : List ℕ)
    (b : Binary A) (hn : Fintype.card X ≤ N) (df : deficiency A t) :
    potential N C A (priceFor (terminal l) s) + (reserve N C 1 l:ℝ) ≤
      (admission N C l s t:ℝ) :=
  (add_le_add (potential_cap ((terminal_fair p).priceFor s) b hn df C) le_rfl).trans
    (cost_bound N C l s ht le_rfl)

end
end BD.Optim.Amplify
