import Proof.Gaussian
import Mathlib.Analysis.MeanInequalities

/-! Both fair-row Fourier bounds in Appendix B of the paper. The ambient
coordinates and test equations may have arbitrary finite index types. -/
namespace BD.Fair
open Finset Matrix Real
open scoped Classical BigOperators
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] {m : ℝ}

omit [DecidableEq X] in
lemma support_eq (v : X → ZMod p) : supp v = univ.filter (fun i => v i ≠ 0) := by
  ext i; simp [supp]

omit [DecidableEq X] in
lemma in_supp (v : X → ZMod p) {i : X} (hi : i ∈ supp v) : v i ≠ 0 := by
  rw [support_eq] at hi
  exact (mem_filter.mp hi).2

omit [DecidableEq X] in
lemma trim (v : X → ZMod p) :
    ∏ i, ‖phase (v i)‖ = ∏ i ∈ supp v, ‖phase (v i)‖ := by
  rw [support_eq]
  apply (prod_filter_of_ne _).symm
  intro i _ h z
  exact h (by simp [z])

omit [DecidableEq X] in
lemma product_decay (v : X → ZMod p) (h : m ≤ (supp v).card) :
    ∏ i, ‖phase (v i)‖ ≤ exp (-2*m/(p:ℝ)^2) := by
  rw [trim]
  apply le_trans (b:=∏ _i ∈ supp v, exp (-2/(p:ℝ)^2))
  · exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi =>
      phase_le _ (in_supp _ hi))
  rw [prod_const,←exp_nat_mul,exp_le_exp,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Equation (10), with m any real lower bound on the nonzero supports. -/
theorem ten (Q : Matrix Y X (ZMod p))
    (h : ∀ a : Y → ZMod p, a ≠ 0 → m ≤ (supp (a ᵥ* Q)).card) :
    pr (fun w : X → Bool => Q *ᵥ vec (ZMod p) (bitrow w) = 0) ≤
      1/(p:ℝ)^Fintype.card Y + exp (-2*m/(p:ℝ)^2) := by
  apply (upper Q).trans
  let c := exp (-2*m/(p:ℝ)^2)
  calc
    _ ≤ 𝔼 a : Y → ZMod p, (flag (a=0) + c) := by
      apply expect_le_expect
      intro a _
      by_cases z : a=0
      · subst a
        rw [flag_of _ rfl]
        simp only [zero_vecMul,Pi.zero_apply,phase_zero,norm_one,prod_const_one]
        exact le_add_of_nonneg_right (exp_pos _).le
      rw [flag_not _ z,zero_add]
      exact product_decay _ (h _ z)
    _ = _ := by
      rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
      rw [sum_eq_single (0 : Y → ZMod p)]
      · rw [flag_of _ rfl]
        simp [ZMod.card,c]
      · intro a _ ha; exact flag_not _ ha
      simp

lemma scalar_inversion (v : X → ZMod p) :
    (↑(pr (fun w : X → Bool => v ⬝ᵥ vec (ZMod p) (bitrow w) = 0)):ℂ) =
    𝔼 a : ZMod p, ∏ i, phase (a*v i) := by
  have one (y : ZMod p) : (↑(flag (y=0)):ℂ) = 𝔼 a : ZMod p, ZMod.stdAddChar (a*y) := by
    rw [orth_scalar]
    split <;> simp [flag, *]
  rw [pr,Complex.ofReal_expect]
  simp_rw [one]
  rw [expect_comm]
  apply expect_congr rfl
  intro a _
  have g (y : X → ZMod p) : a * (v ⬝ᵥ y) = (a • v) ⬝ᵥ y := by
    rw [smul_dotProduct,smul_eq_mul]
  simp_rw [g]
  exact character_bit _

lemma equal_weights {I : Type} (s : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) (hs : 0 < s.card) :
    ∏ i ∈ s, f i ≤ (∑ i ∈ s, (f i)^s.card) / s.card := by
  have q := Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => (f i)^s.card)
    (fun _ _ => zero_le_one) (by simpa using hs) (fun i hi => pow_nonneg (h i hi) _)
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one,prod_pow] at q
  rwa [Real.pow_rpow_inv_natCast (prod_nonneg h) hs.ne'] at q

omit [DecidableEq X] in
lemma scalar_average (v : X → ZMod p) (h : 0 < (supp v).card) :
    (𝔼 a : ZMod p, ∏ i, ‖phase (a*v i)‖) ≤ 𝔼 a : ZMod p, ‖phase a‖^(supp v).card := by
  let s := supp v
  calc
    _ ≤ 𝔼 a : ZMod p, (∑ i ∈ s, ‖phase (a*v i)‖^s.card) / s.card := by
      apply expect_le_expect
      intro a _
      have t : ∏ i, ‖phase (a*v i)‖ = ∏ i ∈ s, ‖phase (a*v i)‖ := by
        unfold s
        rw [support_eq]
        apply (prod_filter_of_ne _).symm
        intro i _ ht z
        exact ht (by simp [z])
      rw [t]
      exact equal_weights s _ (fun _ _ => norm_nonneg _) h
    _ = _ := by
      rw [←expect_div,expect_sum_comm]
      have key (i : X) (hi : i ∈ s) :
          (𝔼 a : ZMod p, ‖phase (a*v i)‖^s.card) = 𝔼 a : ZMod p, ‖phase a‖^s.card :=
        Fintype.expect_equiv (Equiv.mulRight₀ _ (in_supp _ hi)) _ _ (fun _ => rfl)
      rw [sum_congr rfl key,sum_const,nsmul_eq_mul,mul_div_cancel_left₀]
      exact_mod_cast h.ne'

/-- Equation (11), including the exact finite trigonometric expression. -/
theorem eleven (v : X → ZMod p) (h : 0 < (supp v).card) :
    pr (fun w : X → Bool => v ⬝ᵥ vec (ZMod p) (bitrow w) = 0) ≤
      (𝔼 a : ZMod p, |cos (π*a.val/p)|^(supp v).card) ∧
    (𝔼 a : ZMod p, |cos (π*a.val/p)|^(supp v).card) ≤
      1/(p:ℝ) + 4/√((supp v).card:ℝ) := by
  simp_rw [← phase_norm]
  refine ⟨?_,scalar_decay h⟩
  apply le_trans _ (scalar_average v h)
  have t := norm_avg (fun a : ZMod p => ∏ i, phase (a*v i))
  rw [←scalar_inversion,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pr_nn _)] at t
  simpa only [norm_prod] using t

end
end BD.Fair
