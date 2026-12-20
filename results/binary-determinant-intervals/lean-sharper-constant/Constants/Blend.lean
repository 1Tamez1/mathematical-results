import Constants.RowRisk

/-! A monotone comparison process for the change in each modular deficiency. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def blend (u a b : ℝ) := (1-u)*a + u*b

lemma blend_ge {u a b : ℝ} (p : 0 ≤ u) (h : a ≤ b) : a ≤ blend u a b := by
  unfold blend;nlinarith

lemma blend_le {u a b : ℝ} (p : u ≤ 1) (h : a ≤ b) : blend u a b ≤ b := by
  unfold blend;nlinarith

lemma blend_mono {u v a b : ℝ} (p : u ≤ v) (h : a ≤ b) : blend u a b ≤ blend v a b := by
  unfold blend;nlinarith

lemma blend_inc {u a b c e : ℝ} (p : 0 ≤ u) (q : u ≤ 1) (h : a ≤ c) (k : b ≤ e) :
    blend u a b ≤ blend u c e :=
  add_le_add (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-u))
    (mul_le_mul_of_nonneg_left k p)

lemma first_half (hd : 2 ≤ d) : firstRisk d ≤ 1/2 := by
  have b : 2 ≤ middleSize d := hd.trans (by
    simpa [middleSize] using Nat.choose_le_middle 1 d)
  have := middle_pos d
  rw [firstRisk,div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num;exact_mod_cast b

lemma overlap (r : Rate) (hr : 2*r.a < 1) (hd : 1 ≤ d) :
    firstRisk d * secondRisk r d ≤ secondRisk r (d+1) := by
  have h : 0 < 1-2*r.a := by linarith
  by_cases e : d = 1
  · have l : secondRisk r 2 = 1 := min_eq_left ((le_div_iff₀ h).mpr (by nlinarith [sq_nonneg r.a]))
    rw [e,l]
    exact (mul_le_of_le_one_left (second_nn _ _) (first_le _)).trans (second_le _ _)
  apply le_min
  · exact (mul_le_of_le_one_left (second_nn _ _) (first_le _)).trans (second_le _ _)
  calc
    _ ≤ (1-r.a)*((1-r.a)^d/(1-2*r.a)) :=
      mul_le_mul ((first_half (by omega : 2 ≤ d)).trans (by linarith))
        (min_le_right _ _) (second_nn _ _) (by linarith)
    _ = _ := by rw [pow_succ'];ring

def rewind (r : Rate) (f : ℕ → ℝ) (i : ℕ) :=
  let d := max 1 i
  blend (firstRisk d) (blend (secondRisk r d) (f (d-1)) (f d))
    (blend (secondRisk r d) (f d) (f (d+1)))

lemma rewind_pos (r : Rate) (f : ℕ → ℝ) (hd : 1 ≤ d) :
    rewind r f d = blend (firstRisk d) (blend (secondRisk r d) (f (d-1)) (f d))
        (blend (secondRisk r d) (f d) (f (d+1))) := by simp [rewind,max_eq_right hd]

lemma reach {r : Rate} {f : ℕ → ℝ} (hf : Monotone f) (hd : 1 ≤ d) :
    blend (secondRisk r d) (f (d-1)) (f d) ≤ rewind r f d := by
  rw [rewind_pos _ _ hd]
  exact blend_ge (first_nn _) ((blend_le (second_le _ _) (hf (by omega))).trans
    (blend_ge (second_nn _ _) (hf (by omega))))

lemma rewind_le {r : Rate} {f : ℕ → ℝ} (hf : Monotone f) (hd : 1 ≤ d) :
    rewind r f d ≤ blend (firstRisk d * secondRisk r d) (f d) (f (d+1)) := by
  rw [rewind_pos _ _ hd]
  apply le_trans (blend_inc (first_nn _) (first_le _)
    (blend_le (second_le _ _) (hf (by omega))) (le_refl _))
  exact le_of_eq (by unfold blend;ring)

lemma rewind_mono (r : Rate) (hr : 2*r.a < 1) {f : ℕ → ℝ} (hf : Monotone f) :
    Monotone (rewind r f) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact le_rfl
  | succ i =>
    apply le_trans (rewind_le hf (by omega))
    apply le_trans (blend_mono (overlap r hr (by omega)) (hf (by omega)))
    exact reach hf (by omega)

end
end BD.Optim.Amplify
