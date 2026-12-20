import Constants.Rates

/-! Interpolate a block of integer prices. Checking the order of the
prices at the two ends suffices for all intermediate rows. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace DP
variable {a q w j k d t : ℕ} {v u : List ℕ}
variable {s : List ℕ}

def term (e : ℕ) (v : List ℕ) (d : ℕ) := (v.drop d).headD e

def tally (v : List ℕ) (d : ℕ) : ℝ := term cash v (d-1)

def slope (s : List ℕ) (d : ℕ) : ℝ := term 0 s (d-1)

def linear (v s : List ℕ) (j d : ℕ) := tally v d + (j:ℝ)*slope s d

def moved (v s : List ℕ) (j : ℕ) := List.zipWith (fun x z => x+j*z) v s

def level : List ℕ → Bool
  | [] => true
  | x::v => decide (x ≤ v.headD cash) && level v

@[simp] lemma term_empty (e d : ℕ) : term e [] d = e := by simp [term]
@[simp] lemma term_zero (e : ℕ) (v : List ℕ) : term e v 0 = v.headD e := rfl
@[simp] lemma term_step (e x : ℕ) (v : List ℕ) (d : ℕ) :
    term e (x::v) (d+1) = term e v d := rfl

lemma term_mono (ok : level v = true) : Monotone (term cash v) := by
  apply monotone_nat_of_le_succ
  intro d
  induction v generalizing d with
  | nil => simp only [term_empty,le_refl]
  | cons x v ih =>
    simp only [level,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases d with
    | zero => exact ok.1
    | succ i => exact ih ok.2 i

lemma accepted (ok : level v = true) : ScalePrice (tally v) := by
  refine ⟨Nat.cast_nonneg _,rfl,?_⟩
  intro i j ij
  exact Nat.cast_le.mpr (term_mono ok (Nat.sub_le_sub_right ij 1))

lemma moved_eq (sz : v.length = s.length) (j : ℕ) (d : ℕ) :
    term cash (moved v s j) d = term cash v d + j*term 0 s d := by
  induction v generalizing s d with
  | nil =>
    have : s = [] := List.length_eq_zero_iff.mp sz.symm
    simp [this,moved]
  | cons x v ih =>
    cases s with
    | nil => simp at sz
    | cons y s =>
      simp only [List.length_cons,Nat.succ.injEq] at sz
      cases d with
      | zero => rfl
      | succ d => exact ih sz d

lemma tally_moved (sz : v.length = s.length) (j : ℕ) :
    tally (moved v s j) = linear v s j := by
  funext d
  rw [linear,tally,tally,slope,moved_eq sz,Nat.cast_add,Nat.cast_mul]

lemma affine_le {a b c d x y : ℝ} (p : 0 ≤ x) (h : x ≤ y) (i : a ≤ c)
    (j : a+y*b ≤ c+y*d) : a+x*b ≤ c+x*d := by
  rcases le_total b d with t|t
  · exact add_le_add i (mul_le_mul_of_nonneg_left t p)
  linarith only [j,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t)]

lemma linear_good (hv : ScalePrice (tally v)) (hu : ScalePrice (linear v s k))
    (h : j ≤ k) : ScalePrice (linear v s j) := by
  refine ⟨add_nonneg hv.nn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),rfl,?_⟩
  intro i l p
  apply affine_le (Nat.cast_nonneg j) (Nat.cast_le.mpr h) (hv.mono p)
  exact hu.mono p

lemma linear_more (v s : List ℕ) (j d : ℕ) :
    linear v s j d ≤ linear v s (j+1) d := by
  unfold linear slope
  gcongr;omega

lemma linear_zero (v s : List ℕ) : linear v s 0 = tally v := by
  ext d;simp [linear]

lemma start_list (t : ℕ) :
    Portfolio t 0 (tally (List.replicate t 0)) cash saving saving := by
  have ok : level (List.replicate t 0) = true := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,level,ih]
  apply Portfolio.done (accepted ok) _ (Nat.cast_nonneg _)
  simp [tally,term]

end DP
end
end BD.Optim.Flex
