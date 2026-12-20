import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform finite experiments. Conditioning below is an exact double count,
including when events of interest have probability zero. -/
namespace BD
open Finset
open scoped Classical BigOperators
noncomputable section

def flag (P : Prop) : ℝ := if P then 1 else 0
@[simp] lemma flag_of (P : Prop) (h : P) : flag P = 1 := if_pos h
@[simp] lemma flag_not (P : Prop) (h : ¬ P) : flag P = 0 := if_neg h
lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases e : P
  · rw [flag_of P e, flag_of Q (h e)]
  rw [flag_not P e]; exact flag_nn Q

variable {Ω Ι : Type} [Fintype Ω] {P Q : Ω → Prop} {a : ℝ}

def pr (P : Ω → Prop) : ℝ := 𝔼 w, flag (P w)

lemma pr_nn (P : Ω → Prop) : 0 ≤ pr P := expect_nonneg fun _ _ => flag_nn _
lemma pr_le [Nonempty Ω] (P : Ω → Prop) : pr P ≤ 1 :=
  expect_le univ_nonempty fun _ _ => flag_le _
lemma pr_mono (h : ∀ w, P w → Q w) : pr P ≤ pr Q :=
  expect_le_expect fun w _ => flag_mono (h w)
lemma pr_false (h : ∀ w, ¬ P w) : pr P = 0 := by
  exact expect_eq_zero fun w _ => flag_not _ (h w)
lemma pr_exists [Nonempty Ω] (h : pr P < 1) : ∃ w, ¬ P w := by
  by_contra! h'
  exact h.not_ge (le_expect univ_nonempty fun w _ => (flag_of _ (h' w)).ge)

lemma pr_or (P Q : Ω → Prop) : pr (fun w => P w ∨ Q w) ≤ pr P + pr Q := by
  unfold pr
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro w _
  by_cases hp : P w
  · simpa only [flag_of _ hp, flag_of _ (Or.inl hp : P w ∨ Q w)] using
      le_add_of_nonneg_right (a:=(1:ℝ)) (flag_nn (Q w))
  simp [hp,flag]

lemma pr_union (s : Finset Ι) (f : Ι → Ω → Prop) (h : ∀ w, P w → ∃ i ∈ s, f i w) :
    pr P ≤ ∑ i ∈ s, pr (f i) := by
  unfold pr
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro w _
  by_cases hw : P w
  · obtain ⟨i,hi,hu⟩ := h w hw
    exact (flag_mono (fun _ => hu)).trans (single_le_sum (f:=fun i => flag (f i w))
      (fun i _ => flag_nn _) hi)
  rw [flag_not _ hw]
  exact sum_nonneg fun _ _ => flag_nn _

lemma pr_union_le (s : Finset Ι) (f : Ι → Ω → Prop) (h : ∀ w, P w → ∃ i ∈ s, f i w)
    (b : ∀ i ∈ s, pr (f i) ≤ a) : pr P ≤ s.card * a :=
  (pr_union s f h).trans (by simpa using sum_le_card_nsmul s _ a b)

lemma avg_prod [Fintype Ι] (f : Ω × Ι → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ,expect_product]

section Resample
variable [Fintype Ι] [DecidableEq Ι] [Nonempty Ω]

/-- Swap the new independent seed with the old one at site i. -/
theorem resample (i : Ι) (f : (Ι → Ω) → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 x, f (Function.update w i x) := by
  let g : (Ι → Ω) × Ω → (Ι → Ω) × Ω := fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive g := by
    intro z
    simp [g]
  let e : (Ι → Ω) × Ω ≃ (Ι → Ω) × Ω := ⟨g,g,inv,inv⟩
  have t := Fintype.expect_equiv e (fun z => f (Function.update z.1 i z.2))
    (fun z => f z.1) (fun _ => rfl)
  rw [avg_prod,avg_prod] at t
  simpa only [Fintype.expect_const] using t.symm

lemma pr_resample (i : Ι) (P : (Ι → Ω) → Prop) :
    pr P = 𝔼 w, pr (fun x => P (Function.update w i x)) :=
  resample i _

lemma pr_step (i : Ι) (P Q : (Ι → Ω) → Prop)
    (step : ∀ w, pr (fun x => P (Function.update w i x)) ≤ a * flag (Q w)) :
    pr P ≤ a * pr Q := by
  rw [pr_resample i P]; unfold pr; rw [mul_expect]
  exact expect_le_expect fun w _ => step w

/-- A forward conditional estimate. The retained event may only use seeds
unchanged by resampling the current site. -/
lemma pr_cut (i : Ι) (P Q : (Ι → Ω) → Prop)
    (prev : ∀ w x, P (Function.update w i x) → Q w)
    (step : ∀ w, Q w → pr (fun x => P (Function.update w i x)) ≤ a) :
    pr P ≤ a * pr Q := by
  apply pr_step i
  intro w
  by_cases hw : Q w
  · rw [flag_of _ hw,mul_one]; exact step w hw
  rw [flag_not _ hw,mul_zero]
  exact (pr_false (fun x h => hw (prev w x h))).le

lemma pr_many [LinearOrder Ι] (f : Ι → (Ι → Ω) → Prop) (s : Finset Ι) (ha : 0 ≤ a)
    (past : ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ w x, f i (Function.update w j x) → f i w)
    (step : ∀ i ∈ s, ∀ w, pr (fun x => f i (Function.update w i x)) ≤ a) :
    pr (fun w => ∀ i ∈ s, f i w) ≤ a^s.card := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with h|h
  · subst s; simpa using pr_le (fun w => ∀ i ∈ (∅ : Finset Ι), f i w)
  let j := s.max' h
  have hj : j ∈ s := s.max'_mem h
  have sub := erase_subset j s
  have hr := ih _ (erase_ssubset hj)
    (fun i hi l hl => past i (sub hi) l (sub hl)) (fun i hi => step i (sub hi))
  have key : pr (fun w => ∀ i ∈ s, f i w) ≤
      a * pr (fun w => ∀ i ∈ s.erase j, f i w) := by
    apply pr_cut j
    · intro w x e i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      exact past i mem j hj (lt_of_le_of_ne (le_max' _ _ mem) ne) w x (e i mem)
    intro w _
    exact (pr_mono (fun _ e => e j hj)).trans (step j hj w)
  refine key.trans ((mul_le_mul_of_nonneg_left hr ha).trans ?_)
  rw [← pow_succ',card_erase_add_one hj]
end Resample
end
end BD
