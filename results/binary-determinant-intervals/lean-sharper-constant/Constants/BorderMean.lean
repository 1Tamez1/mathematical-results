import Constants.OptimalLine

/-! The average over columns of the best new row is already as good as
the majority growth estimate. This simultaneously prices the first miss. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def linearBorder (A : Matrix X X ℤ) (x : X → ℤ) :=
  detAt (adjoin A 0 x 0) (.inr ())

lemma eval_border (A : Matrix X X ℤ) (x : X → ℤ) (y : X ⊕ Unit → ℤ) :
    linearBorder A x y = ((adjoin A (y ∘ Sum.inl) x (y (.inr ()))).det:ℝ) := by
  have e : (adjoin A 0 x 0).updateRow (.inr ()) y = adjoin A (y ∘ Sum.inl) x (y (.inr ())) := by
    ext (i|i) (j|j) <;> simp [adjoin,wide,rim]
  simp [linearBorder,detAt,e]

lemma eval_rim (A : Matrix X X ℤ) (x y : X → ℤ) (z : ℤ) :
    linearBorder A x (rim y z) = ((adjoin A y x z).det:ℝ) := eval_border _ _ _

def peak (A : Matrix X X ℤ) (w : X → Bool) := value (linearBorder A (vecBit w))

lemma border_form (A : Matrix X X ℤ) (y : X ⊕ Unit → ℤ) :
    Form (fun w : X → Bool => linearBorder A (vecBit w) y) := by
  have eq (w : X → Bool) : linearBorder A (vecBit w) y =
      linearBorder Aᵀ (y ∘ Sum.inl) (rim (vecBit w) (y (.inr ()))) := by
    rw [eval_border,eval_rim,←det_transpose (adjoin A _ _ _),transpose_extend]
  simp_rw [eq]
  exact rim_form _ _

lemma peak_env (A : Matrix X X ℤ) : Envelope (peak A) := by
  intro v
  let y := best (linearBorder A (vecBit v))
  exact ⟨_,border_form A y,rfl,fun w => optimal _ _ (best_bits _)⟩

lemma last_one (A : Matrix X X ℤ) (x : X → ℤ) :
    linearBorder A x (pick (.inr ())) = (A.det:ℝ) := by
  rw [show (pick (.inr ()) : X ⊕ Unit → ℤ) = rim 0 1 by
      ext (i|i) <;> simp [pick,rim],eval_rim,plus_corner]
  have z : (adjoin A 0 x 0).det = 0 := by
    apply det_eq_zero_of_row_eq_zero (.inr ())
    rintro (i|i) <;> rfl
  rw [z,zero_add]

lemma special (A : Matrix X X ℤ) (i : X) :
    linearBorder A (Aᵀ i) (pick (.inl i)) = -(A.det:ℝ) := by
  rw [show (pick (.inl i) : X ⊕ Unit → ℤ) = rim (pick i) 0 by
      ext (j|j) <;> simp [pick,rim,Pi.single_apply],eval_rim]
  have z : (adjoin A (pick i) (Aᵀ i) 1).det = 0 := by
    apply det_zero_of_column_eq (show (Sum.inl i : X ⊕ Unit) ≠ .inr () by simp)
    rintro (j|j) <;> simp [adjoin,wide,col1,rim,pick]
  rw [plus_corner] at z
  exact_mod_cast (show (adjoin A (pick i) (Aᵀ i) 0).det = -A.det by omega)

lemma all_one (A : Matrix X X ℤ) : linearBorder A 0 1 = (A.det:ℝ) := by
  rw [show (1 : X ⊕ Unit → ℤ) = rim 1 1 by ext (j|j) <;> rfl,eval_rim,plus_corner]
  have z : (adjoin A 1 0 0).det = 0 := by
    apply det_eq_zero_of_column_eq_zero (.inr ())
    rintro (i|i) <;> rfl
  rw [z,zero_add]

lemma on_cube (x : X → ℤ) (h : ∀ i, Bit (x i)) : ∃ w, vecBit w = x := by
  refine ⟨fun i => decide (x i=1),?_⟩
  ext i;rcases h i with u|u <;> simp [u,vecBit,token]

def growth (n : ℕ) := (1+0.795*√((n:ℝ)+1))/2

theorem peak_mean (b : Binary A) (hn : 99 ≤ Fintype.card X) :
    growth (Fintype.card X) * |(A.det:ℝ)| ≤ 𝔼 w, peak A w := by
  let F (w : X → Bool) := linearBorder A (vecBit w)
  let c := influence (Fintype.card X+1)
  let D := |(A.det:ℝ)|
  have one : c*D ≤ 𝔼 w, |F w 1| := by
    obtain ⟨v,hv⟩ := on_cube (0 : X → ℤ) (fun _ => zero_bit)
    have h := mean_abs _ (border_form A 1) v
    simpa only [hv,all_one] using h
  have each (i : X) : c*D ≤ 𝔼 w, |F w (pick (.inl i))| := by
    obtain ⟨v,hv⟩ := on_cube (Aᵀ i) (fun j => b j i)
    have h := mean_abs _ (border_form A (pick (.inl i))) v
    simpa only [hv,special,abs_neg] using h
  have rise : (Fintype.card X:ℝ)*(c*D) ≤ ∑ i : X, 𝔼 w, |F w (pick (.inl i))| := by
    simpa using sum_le_sum (s:=univ) (fun i _ => each i)
  have pay : (0.795*√((Fintype.card X:ℝ)+1))*D ≤
      (Fintype.card X:ℝ)*(c*D)+c*D := by
    have e := influence_lower (show 100 ≤ Fintype.card X+1 by omega)
    rw [Nat.cast_add,Nat.cast_one] at e
    unfold c
    linarith only [mul_le_mul_of_nonneg_right e (abs_nonneg (A.det:ℝ))]
  have cost : (∑ i : X, 𝔼 w, |F w (pick (.inl i))|)+D+(𝔼 w, |F w 1|) ≤ 2*𝔼 w, peak A w := by
    rw [←expect_sum_comm,←Fintype.expect_const (ι:=X → Bool) D,
      ←expect_add_distrib,←expect_add_distrib,mul_expect]
    apply expect_le_expect
    intro w _
    have t := absolute_line (F w)
    rw [Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)] at t
    simpa only [F,show (default : Unit) = () from rfl,last_one] using t
  change growth (Fintype.card X) * D ≤ _
  unfold growth
  linarith only [rise,one,pay,cost]

end
end BD.Optim.Amplify
