import Constants.Gauge

/-! Conditional price of a single adaptive update. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {z : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n}

def shock (t : ℕ) (A : Square n) (s : Finset (Fin n)) (p : Nat.Primes) (x : Fin n → ℤ) :=
  countAt A s p + t + 1 ≤ n ∧ vec (PF p) x ∈ rows (PF p) A s

def price (z : ℝ) (t : ℕ) (A : Square n) (s : Finset (Fin n)) (x : Fin n → ℤ) :=
  ∑ p ∈ divisors A.det, (z-1)*(1+stake z t A s p)*flag (shock t A s p x)

lemma price_nn (hz : 1 ≤ z) (t : ℕ) (A : Square n) (s : Finset (Fin n)) (x : Fin n → ℤ) :
    0 ≤ price z t A s x := sum_nonneg fun _ _ =>
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hz)
    (add_nonneg zero_le_one (meter_nn hz _ _ _ _))) (flag_nn _)

lemma float_sum {I : Type} (S U : Finset I) (f : I → ℝ)
    (pos : ∀ i, 0 ≤ f i) (sub : ∀ i ∈ S, f i ≠ 0 → i ∈ U) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ U, f i := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=U)) (fun i _ _ => pos i)).trans
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro i hi hu
  by_contra h
  exact hu (sub i ((mem_union.mp hi).resolve_right hu) h)

lemma gauge_step (hz : 1 ≤ z) (nz : A.det ≠ 0) (hi : i ∉ s) (t : ℕ) (x : Fin n → ℤ) :
    gauge z t (A.updateRow i x) (insert i s) ≤ gauge z t A s + price z t A s x := by
  let B := A.updateRow i x
  have eq (p : Nat.Primes) : rows (PF p) B (insert i s) =
      grow (rows (PF p) A s) (vec (PF p) x) := by
    have old : rows (PF p) B s = rows (PF p) A s := rows_congr fun j hj =>
      updateRow_ne (show j ≠ i by rintro rfl;contradiction)
    rw [rows_insert,old,show B i=x from updateRow_self]
  have mono (p : Nat.Primes) : countAt A s p ≤ countAt B (insert i s) p := by
    unfold countAt;rw [eq];exact finrank_mono (le_grow _ _)
  have old : ∑ p ∈ divisors B.det, stake z t B (insert i s) p ≤
      ∑ p ∈ divisors A.det, stake z t B (insert i s) p := by
    apply float_sum
    · exact fun _ => meter_nn hz _ _ _ _
    intro p _ h
    apply paid_mem (s:=s) nz
    by_contra! no
    have w := mono p
    have r : (insert i s).card - countAt B (insert i s) p - 1 = 0 := by
      rw [card_insert_of_notMem hi];omega
    exact h (by simp [stake,meter,r])
  unfold gauge price
  rw [add_assoc,←sum_add_distrib]
  apply add_le_add le_rfl (old.trans _)
  apply sum_le_sum
  intro p _
  unfold stake shock
  rw [card_insert_of_notMem hi]
  apply meter_step hz (mono p)
  intro ne
  unfold countAt
  rw [eq,rank_grow ne]

lemma law_sum {Ω I : Type} [Fintype Ω] (μ : Law Ω) (S : Finset I) (f : I → Ω → ℝ) :
    μ.E (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, μ.E (f i) := by
  simp only [Law.E,mul_sum]
  exact sum_comm

lemma price_expect (hz : 1 ≤ z) (b : Binary A) (hi : s.card ≤ i.val)
    (t : ℕ) (x : Fin n → ℤ) (bx : ∀ j, Bit (x j)) (r : Rate) :
    ((coin r).iid (Fin n)).E (fun w => price z t A s (trial x w)) ≤
      (z-1)*(1-r.a)^width t i * gauge z t A s := by
  let μ := (coin r).iid (Fin n)
  let q := (1-r.a)^width t i
  have nn : 0 ≤ q := pow_nonneg (by linarith [r.half]) _
  have ps (p : Nat.Primes) : μ.prob (fun w => shock t A s p (trial x w)) ≤ q := by
    by_cases h : countAt A s p + t + 1 ≤ n
    · apply (μ.prob_mono (Q:=fun w => vec (PF p) (trial x w) ∈ rows (PF p) A s)
        (fun _ hw => hw.2)).trans
      apply biased_pivots r x bx _ (width t i)
      have := rows_rank_le (K:=PF p) A s
      unfold countAt at h
      rw [Fintype.card_fin];unfold width;omega
    exact (μ.zero_prob (fun _ hw => h hw.1)).le.trans nn
  have cmp (p : Nat.Primes) : μ.E (fun w =>
        (z-1)*(1+stake z t A s p)*flag (shock t A s p (trial x w))) ≤
        (z-1)*q*(1+stake z t A s p) := by
    rw [μ.factor,mul_right_comm (z-1) q]
    exact mul_le_mul_of_nonneg_left (ps p)
      (mul_nonneg (sub_nonneg.mpr hz) (add_nonneg zero_le_one (meter_nn hz _ _ _ _)))
  unfold price
  rw [law_sum _ _ (fun p w => (z-1)*(1+stake z t A s p)*flag (shock t A s p (trial x w)))]
  apply (sum_le_sum (s:=divisors A.det) (fun p _ => cmp p)).trans
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hz) nn)
  apply add_le_add _ le_rfl
  have half := divisor_half b
  rw [Fintype.card_fin] at half
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact_mod_cast half

end
end BD.Optim.Flex
