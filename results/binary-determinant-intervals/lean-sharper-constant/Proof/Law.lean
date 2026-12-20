import Proof.Chance

/-! Finite laws with arbitrary real weights. All conditioning needed for the
independent-flip version of the transfer theorem is a product-weight-preserving swap. -/
namespace BD
open Finset
open scoped Classical
noncomputable section

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nn : ∀ w, 0 ≤ mass w
  total : ∑ w, mass w = 1

namespace Law
variable {Ω I : Type} [Fintype Ω] (μ : Law Ω)
def E (g : Ω → ℝ) := ∑ w, μ.mass w * g w
def prob (P : Ω → Prop) := μ.E fun w => flag (P w)

lemma const (r : ℝ) : μ.E (fun _ => r) = r := by rw [E,←sum_mul,μ.total,one_mul]
lemma add (f g : Ω → ℝ) : μ.E (fun w => f w + g w) = μ.E f + μ.E g := by
  simp only [E,mul_add,sum_add_distrib]
lemma factor (a : ℝ) (g : Ω → ℝ) : μ.E (fun w => a * g w) = a * μ.E g := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : μ.E f ≤ μ.E g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (μ.nn w)
lemma prob_le (P : Ω → Prop) : μ.prob P ≤ 1 :=
  (μ.mono (g:=fun _ => 1) fun _ => flag_le _).trans (μ.const _).le
lemma prob_nonneg (P : Ω → Prop) : 0 ≤ μ.prob P :=
  (μ.const 0).ge.trans (μ.mono fun _ => flag_nn _)
lemma prob_mono {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : μ.prob P ≤ μ.prob Q :=
  μ.mono fun w => flag_mono (h w)
lemma zero_prob {P : Ω → Prop} (h : ∀ w, ¬ P w) : μ.prob P = 0 := by
  unfold prob; simp only [flag_not _ (h _), const]
lemma union_le {P : Ω → Prop} (s : Finset I) (f : I → Ω → Prop)
    (h : ∀ w, P w → ∃ i ∈ s, f i w) {a : ℝ} (b : ∀ i ∈ s, μ.prob (f i) ≤ a) :
    μ.prob P ≤ s.card * a := by
  apply le_trans (b:=∑ i ∈ s, μ.prob (f i)) _ (by simpa using sum_le_card_nsmul s _ a b)
  unfold prob E
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun w _ => ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nn w)
  by_cases hw : P w
  · obtain ⟨i,hi,hu⟩ := h w hw
    exact (flag_mono (fun _ => hu)).trans (single_le_sum (f:=fun i => flag (f i w))
      (fun i _ => flag_nn _) hi)
  change flag (P w) ≤ _
  rw [flag_not _ hw]
  exact sum_nonneg fun _ _ => flag_nn _

lemma or_le (P Q : Ω → Prop) : μ.prob (fun w => P w ∨ Q w) ≤ μ.prob P + μ.prob Q := by
  unfold prob; rw [←μ.add]
  apply μ.mono
  intro w
  by_cases hp : P w
  · exact (flag_le _).trans ((flag_of _ hp).ge.trans (le_add_of_nonneg_right (flag_nn _)))
  simp [hp,flag]

variable [Fintype I]

lemma index {g : I → Ω → Prop} {a : ℝ} (h : ∀ i, μ.prob (g i) ≤ a) :
    μ.prob (fun w => ∃ i, g i w) ≤ Fintype.card I * a := by
  simpa only [card_univ] using μ.union_le (P:=fun w => ∃ i, g i w) univ g
    (by rintro w ⟨i,hi⟩; exact ⟨i,mem_univ _,hi⟩) (fun i _ => h i)

def iid (I : Type) [Fintype I] [DecidableEq I] : Law (I → Ω) where
  mass w := ∏ i, μ.mass (w i)
  nn _ := prod_nonneg fun _ _ => μ.nn _
  total := by
    rw [←Fintype.prod_sum (fun (_ : I) (x : Ω) => μ.mass x)]
    simp [μ.total]

variable [DecidableEq I]

lemma swapped (i : I) (w : I → Ω) (x : Ω) :
    (μ.iid I).mass (Function.update w i x) * μ.mass (w i) =
    (μ.iid I).mass w * μ.mass x := by
  change (∏ j, μ.mass ((Function.update w i x) j)) * μ.mass (w i) = (∏ j, μ.mass (w j)) * μ.mass x
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ (fun j => μ.mass (w j)) (mem_univ i),
    Function.update_self]
  have e : (∏ j ∈ univ.erase i, μ.mass (Function.update w i x j)) =
      ∏ j ∈ univ.erase i, μ.mass (w j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e]; ring

theorem resample (i : I) (g : (I → Ω) → ℝ) :
    (μ.iid I).E g = (μ.iid I).E fun w => μ.E fun x => g (Function.update w i x) := by
  let f : (I → Ω) × Ω → (I → Ω) × Ω := fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive f := by intro z; simp [f]
  let e : (I → Ω) × Ω ≃ (I → Ω) × Ω := ⟨f,f,inv,inv⟩
  let G (z : (I → Ω) × Ω) := (μ.iid I).mass z.1 * (μ.mass z.2 * g z.1)
  have u : (μ.iid I).E g = ∑ z, G z := by
    rw [Fintype.sum_prod_type]
    simp only [G,←mul_sum,←sum_mul,μ.total,one_mul,E]
  rw [u,← Fintype.sum_equiv e (G ∘ e) G (fun _ => rfl),Fintype.sum_prod_type]
  unfold E
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change (μ.iid I).mass (Function.update w i x) * (μ.mass (w i) * g (Function.update w i x)) = _
  rw [←mul_assoc,swapped,mul_assoc]

lemma many [LinearOrder I] (f : I → (I → Ω) → Prop) (s : Finset I) {a : ℝ} (ha : 0 ≤ a)
    (past : ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ w x, f i (Function.update w j x) → f i w)
    (step : ∀ i ∈ s, ∀ w, μ.prob (fun x => f i (Function.update w i x)) ≤ a) :
    (μ.iid I).prob (fun w => ∀ i ∈ s, f i w) ≤ a^s.card := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with h|h
  · subst s; simpa using (μ.iid I).prob_le (fun w => ∀ i ∈ (∅ : Finset I), f i w)
  let j := s.max' h
  have hj : j ∈ s := max'_mem s h
  have sub := erase_subset j s
  have hr := ih _ (erase_ssubset hj) (fun i hi l hl => past i (sub hi) l (sub hl))
    (fun i hi => step i (sub hi))
  have key : (μ.iid I).prob (fun w => ∀ i ∈ s, f i w) ≤
      a * (μ.iid I).prob (fun w => ∀ i ∈ s.erase j, f i w) := by
    unfold prob; rw [μ.resample j,← (μ.iid I).factor]
    apply (μ.iid I).mono
    intro w
    change μ.prob (fun x => ∀ i ∈ s, f i (Function.update w j x)) ≤ _
    change _ ≤ a * flag (∀ i ∈ s.erase j, f i w)
    by_cases hw : ∀ i ∈ s.erase j, f i w
    · rw [flag_of _ hw,mul_one]
      exact (μ.prob_mono (fun _ e => e j hj)).trans (step j hj w)
    rw [flag_not _ hw,mul_zero]
    apply le_of_eq
    apply μ.zero_prob
    intro x e
    apply hw
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    exact past i mem j hj (lt_of_le_of_ne (le_max' _ _ mem) ne) w x (e i mem)
  refine key.trans ((mul_le_mul_of_nonneg_left hr ha).trans ?_)
  rw [←pow_succ',card_erase_add_one hj]
end Law
end
end BD
