import Proof.Phase
import Proof.ShortSupport

/-! Exact finite Fourier inversion of every fair binary row test. -/
namespace BD.Fair
open Finset Matrix Presentation.DetRange
open scoped Classical BigOperators
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime]

def bitrow (w : X → Bool) : X → ℤ := fun i => if w i then 1 else 0
omit [Fintype X] [DecidableEq X] in
lemma bits (w : X → Bool) (i : X) : Bit (bitrow w i) := by
  unfold bitrow; split <;> first | exact one_bit | exact zero_bit

omit [DecidableEq X] [Fintype X] in
lemma char_sum (s : Finset X) (v : X → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, v i) = ∏ i ∈ s, ZMod.stdAddChar (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

lemma character_product {Ω : Type} [Fintype Ω] (f : X → Ω → ZMod p) :
    (𝔼 w : X → Ω, ZMod.stdAddChar (∑ i, f i (w i))) =
      ∏ i, (𝔼 t, ZMod.stdAddChar (f i t)) := by
  simp_rw [char_sum,Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum (fun i t => ZMod.stdAddChar (f i t)),prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]

lemma character_bit (v : X → ZMod p) :
    (𝔼 w : X → Bool, ZMod.stdAddChar (v ⬝ᵥ vec (ZMod p) (bitrow w))) =
      ∏ i, phase (v i) := by
  rw [show (𝔼 w : X → Bool, ZMod.stdAddChar (v ⬝ᵥ vec (ZMod p) (bitrow w))) =
      ∏ i, (𝔼 t : Bool, ZMod.stdAddChar (v i * ((↑(if t then 1 else (0:ℤ))) : ZMod p))) from
        character_product (fun i (t : Bool) => v i * ((↑(if t then 1 else (0:ℤ))) : ZMod p))]
  apply prod_congr rfl
  intro i _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [phase,add_comm]

lemma orth_scalar (y : ZMod p) :
    (𝔼 t : ZMod p, ZMod.stdAddChar (t*y)) = if y=0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card,AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar p)]
  split
  · exact div_self (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (ZMod p):ℂ) ≠ 0)
  simp

lemma orth_vector (y : Y → ZMod p) :
    (↑(flag (y=0)):ℂ) = 𝔼 a : Y → ZMod p, ZMod.stdAddChar (a ⬝ᵥ y) := by
  rw [show (𝔼 a : Y → ZMod p, ZMod.stdAddChar (a ⬝ᵥ y)) =
     ∏ i, (𝔼 t : ZMod p, ZMod.stdAddChar (t * y i)) from character_product (fun i t => t*y i)]
  simp_rw [orth_scalar]
  rw [prod_boole]
  simp [flag,funext_iff,apply_ite]

theorem inversion (Q : Matrix Y X (ZMod p)) :
    (↑(pr (fun w : X → Bool => Q *ᵥ vec (ZMod p) (bitrow w) = 0)):ℂ) =
    𝔼 a : Y → ZMod p, ∏ i, phase ((a ᵥ* Q) i) := by
  rw [pr,Complex.ofReal_expect]
  simp_rw [orth_vector,dotProduct_mulVec]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => character_bit _

lemma norm_avg {Ω : Type} [Fintype Ω] (g : Ω → ℂ) :
    ‖𝔼 a, g a‖ ≤ 𝔼 a, ‖g a‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem upper (Q : Matrix Y X (ZMod p)) :
    pr (fun w : X → Bool => Q *ᵥ vec (ZMod p) (bitrow w) = 0) ≤
      𝔼 a : Y → ZMod p, ∏ i, ‖phase ((a ᵥ* Q) i)‖ := by
  have t := norm_avg (fun a : Y → ZMod p => ∏ i, phase ((a ᵥ* Q) i))
  rw [←inversion,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pr_nn _)] at t
  simpa only [norm_prod] using t

end
end BD.Fair
