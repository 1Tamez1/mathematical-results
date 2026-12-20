import Presentation.FanFaces
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Probability of an odd evaluation on a random ordered tuple.
Cochains may be inhomogeneous. Only the indicated degree is charged.
The degree convention in mass uses the length, hence mass 0 is the
weight of the augmentation slot. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable [Fintype X]

def mass : ℕ → Co X → ℝ
  | 0, f => if f [] = 0 then 0 else 1
  | n+1, f => (∑ x : X, mass n (cone x f)) / Fintype.card X

lemma mass_next (n : ℕ) (f : Co X) : mass (n+1) f =
    (∑ x : X, mass n (cone x f)) / Fintype.card X := by rw [mass]

lemma mass_nonneg (n : ℕ) (f : Co X) : 0 ≤ mass n f := by
  induction n generalizing f with
  | zero => rw [mass]; split <;> norm_num
  | succ n ih =>
    rw [mass]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity)

@[simp] lemma mass_zero (n : ℕ) : mass n (0 : Co X) = 0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have e (x : X) : cone x (0 : Co X) = 0 := rfl
    simp [mass,e,ih]

lemma mass_add (n : ℕ) (f g : Co X) : mass n (f+g) ≤ mass n f + mass n g := by
  induction n generalizing f g with
  | zero =>
    simp only [mass,Pi.add_apply]
    split_ifs <;> norm_num
    simp_all
  | succ n ih =>
    rw [mass,mass,mass,← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun x _ => ih (cone x f) (cone x g)

lemma mass_sum (n : ℕ) (s : Finset ι) (f : ι → Co X) :
    mass n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s e ih =>
    rw [sum_insert e,sum_insert e]
    exact (mass_add _ _ _).trans (add_le_add le_rfl ih)

omit [Fintype X] in
lemma cob_sum (s : Finset ι) (f : ι → Co X) :
    cob (∑ i ∈ s, f i) = ∑ i ∈ s, cob (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cob_zero]
  | @insert a s e ih => rw [sum_insert e,sum_insert e,cob_add,ih]

variable [Nonempty X]

lemma card_pos : 0 < (Fintype.card X : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma anchor (n : ℕ) (f : Co X) : ∃ x, mass n (cone x f) ≤ mass (n+1) f := by
  obtain ⟨x,_,e⟩ := univ.exists_min_image (fun x => mass n (cone x f)) univ_nonempty
  refine ⟨x,?_⟩
  rw [mass,le_div_iff₀ card_pos,mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun y hy => e y hy)

lemma cofilling (n : ℕ) (f : Co X) (p : cob f = 0) :
    ∃ g, cob g = f ∧ mass n g ≤ mass (n+1) f := by
  obtain ⟨x,a⟩ := anchor n f
  refine ⟨cone x f,?_,a⟩
  have v := cob_head x f
  rw [p,show cone x (0 : Co X) = 0 from rfl] at v
  funext s
  have e := congrFun v s
  simp only [Pi.zero_apply, Pi.add_apply] at e
  exact ((eq_neg_of_add_eq_zero_left e.symm).trans (ZMod.neg_eq_self_mod_two _)).symm

lemma mass_cob (n : ℕ) (f : Co X) : mass (n+1) (cob f) ≤ (n+1 : ℝ)*mass n f := by
  induction n generalizing f with
  | zero =>
    have e (x : X) : mass 0 (cone x (cob f)) = mass 0 f := by simp [mass,cone,cob]
    rw [mass_next]
    simp only [e,sum_const,card_univ,nsmul_eq_mul,Nat.cast_zero,zero_add,one_mul]
    exact le_of_eq (mul_div_cancel_left₀ _ (card_pos (X:=X)).ne')
  | succ n ih =>
    rw [mass]
    calc
      _ ≤ (∑ x : X, (mass (n+1) f + (n+1 : ℝ) * mass n (cone x f))) / Fintype.card X := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro x _
        rw [cob_head]
        exact (mass_add _ _ _).trans (add_le_add le_rfl (ih _))
      _ = _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
          add_div,mul_div_cancel_left₀ _ (card_pos (X:=X)).ne',mul_div_assoc,
          ← mass, Nat.cast_succ]
        ring

end
end Presentation.Mesh
