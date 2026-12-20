import Constants.Effective

/-! Product laws varying by row and a weighted tail bound. These
are inhomogeneous extensions of Proof.Law and Optim.weighted_tests. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I]

def product (μ : I → Law Ω) : Law (I → Ω) where
  mass w := ∏ i, (μ i).mass (w i)
  nn _ := prod_nonneg fun i _ => (μ i).nn _
  total := by
    rw [←Fintype.prod_sum (fun (i : I) (x : Ω) => (μ i).mass x)]
    simp [Law.total]

variable (μ : I → Law Ω)

lemma swapped (i : I) (w : I → Ω) (x : Ω) :
    (product μ).mass (Function.update w i x) * (μ i).mass (w i) =
    (product μ).mass w * (μ i).mass x := by
  change (∏ j, (μ j).mass ((Function.update w i x) j)) * (μ i).mass (w i) = (∏ j, (μ j).mass (w j)) * (μ i).mass x
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ (fun j => (μ j).mass (w j)) (mem_univ i),
    Function.update_self]
  have e : (∏ j ∈ univ.erase i, (μ j).mass (Function.update w i x j)) =
      ∏ j ∈ univ.erase i, (μ j).mass (w j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e]; ring

theorem resample (i : I) (g : (I → Ω) → ℝ) :
    (product μ).E g = (product μ).E fun w => (μ i).E fun x => g (Function.update w i x) := by
  let f : (I → Ω) × Ω → (I → Ω) × Ω := fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive f := by intro z; simp [f]
  let e : (I → Ω) × Ω ≃ (I → Ω) × Ω := ⟨f,f,inv,inv⟩
  let G (z : (I → Ω) × Ω) := (product μ).mass z.1 * ((μ i).mass z.2 * g z.1)
  have u : (product μ).E g = ∑ z, G z := by
    rw [Fintype.sum_prod_type]
    simp only [G,←mul_sum,←sum_mul,(μ i).total,one_mul,Law.E]
  rw [u,← Fintype.sum_equiv e (G ∘ e) G (fun _ => rfl),Fintype.sum_prod_type]
  unfold Law.E
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change (product μ).mass (Function.update w i x) * ((μ i).mass (w i) * g (Function.update w i x)) = _
  rw [←mul_assoc,swapped μ,mul_assoc]

variable [LinearOrder I]

theorem many_tests (μ : I → Law Ω) (f : I → (I → Ω) → Prop) (s : Finset I)
    (u : I → ℝ) (z : ℝ) (hz : 1 ≤ z) (a : ℕ)
    (past : ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ w x, f i (Function.update w j x) = f i w)
    (step : ∀ i ∈ s, ∀ w, (μ i).prob (fun x => f i (Function.update w i x)) ≤ u i) :
    (product μ).prob (fun w => a ≤ (s.filter fun i => f i w).card) ≤
      exp (∑ i ∈ s, z*u i) / z^a := by
  let ν := product μ
  let g (i : I) (w : I → Ω) := 1 + z * flag (f i w)
  let F (t : Finset I) (w : I → Ω) := ∏ i ∈ t, g i w
  have zp : 0 < z := by linarith
  have g1 (i w) : 1 ≤ g i w :=
    le_add_of_nonneg_right (mul_nonneg zp.le (flag_nn _))
  have pos (t : Finset I) (w) : 0 ≤ F t w := prod_nonneg (fun i _ => zero_le_one.trans (g1 i w))
  have upper (t : Finset I) (sub : t ⊆ s) : ν.E (F t) ≤ exp (∑ i ∈ t, z*u i) := by
    induction t using Finset.induction_on_max with
    | h0 => simp [F,Law.const]
    | step j t lt ih =>
      have jt : j ∉ t := fun hj => (lt j hj).false
      have js := sub (mem_insert_self _ _)
      have ts := (subset_insert j t).trans sub
      rw [sum_insert jt,exp_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih ts) (exp_pos _).le)
      rw [←ν.factor]
      change (product μ).E _ ≤ _
      rw [resample μ j]
      apply Law.mono
      intro w
      have eq (x) : F (insert j t) (Function.update w j x) =
          F t w * (1+z*flag (f j (Function.update w j x))) := by
        unfold F
        rw [prod_insert jt,mul_comm]
        congr 1
        exact prod_congr rfl fun i hi => by
          unfold g
          rw [past i (ts hi) j js (lt i hi)]
      simp only [eq]
      rw [Law.factor,Law.add,Law.const,Law.factor,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (pos _ _)
      rw [add_comm]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (step j js w) zp.le) _).trans
        (add_one_le_exp _)
  rw [le_div_iff₀ (pow_pos zp _),mul_comm]
  unfold Law.prob
  rw [←Law.factor]
  apply le_trans _ (upper s Subset.rfl)
  apply Law.mono
  intro w
  let T := s.filter (fun i => f i w)
  change z^a * flag (a ≤ T.card) ≤ _
  by_cases small : a ≤ T.card
  · rw [flag_of _ small,mul_one]
    apply (pow_le_pow_right₀ hz small).trans
    rw [← prod_const]
    apply le_trans (b:=F T w)
    · apply prod_le_prod (fun _ _ => zp.le)
      intro i hi
      unfold g
      rw [flag_of _ (mem_filter.mp hi).2,mul_one]
      linarith
    unfold F
    rw [←prod_sdiff (show T ⊆ s from filter_subset _ _)]
    apply le_mul_of_one_le_left (pos T w)
    simpa using prod_le_prod (s:=s \ T) (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
      (fun i _ => g1 i w)
  rw [flag_not _ small,mul_zero]
  exact pos _ _

end
end BD.Optim.Flex
