import Proof.CoprimeEstimate

/-! Multiples of two different primes above the square root of the
interval length are disjoint in the first interval. This bounds the
cost of one group of primes without a distribution theorem. -/
namespace BD.Sieve
open Finset Real
open scoped Classical
noncomputable section

variable {N : ℕ} {s : Finset ℕ}

lemma band_multiples (a : ∀ i ∈ s, Nat.Prime i)
    (big : ∀ i ∈ s, Nat.sqrt N < i) :
    ∑ i ∈ s, (hits ∅ i 0 N).card ≤ N := by
  let g (i : ℕ) := hits ∅ i 0 N
  have pair : (s:Set ℕ).PairwiseDisjoint g := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x h1 h2
    have d := (Nat.coprime_primes (a i hi) (a j hj)).mpr ne
    have t := d.mul_dvd_of_dvd_of_dvd (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have hx := mem_Ioc.mp (mem_filter.mp h1).1
    have z := (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul (big i hi) (big j hj))
    have := Nat.le_of_dvd hx.1 t
    omega
  have sub : s.biUnion g ⊆ Ioc 0 (0+N) := by
    intro x h
    obtain ⟨i,_,e⟩ := mem_biUnion.mp h
    exact (mem_filter.mp e).1
  rw [← card_biUnion pair]
  simpa using card_le_card sub

lemma band_sum (a : ∀ i ∈ s, Nat.Prime i)
    (big : ∀ i ∈ s, Nat.sqrt N < i) (hp : 0 < N) (size : s.card ≤ N) :
    ∑ i ∈ s, 1/(i:ℝ) ≤ 2 := by
  have bound : ∑ i ∈ s, ((hits ∅ i 0 N).card:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast band_multiples a big
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ)<N)
  rw [mul_sum]
  have hits_bound (i : ℕ) (h : i ∈ s) :
      (N:ℝ)*(1/(i:ℝ)) ≤ (hits ∅ i 0 N).card+1 := by
    rw [← mul_div_assoc,mul_one]
    linarith only [(abs_le.mp (raw_error (z:=0) (L:=N) (a i h).pos)).1]
  apply (sum_le_sum hits_bound).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [bound,show (s.card:ℝ) ≤ N by exact_mod_cast size]

lemma exp_six : exp 6 ≤ 2^9 := by
  have h : (1:ℝ)/2 ≤ exp (-(2/3)) := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -1/24+1)
      (add_one_le_exp (-1/24)) 16
    rw [← exp_nat_mul] at e
    norm_num at e
    exact le_trans (by norm_num) e
  rw [exp_neg,← one_div,one_div_le_one_div (by norm_num) (exp_pos _)] at h
  have e := pow_le_pow_left₀ (exp_pos _).le h 9
  rw [← exp_nat_mul] at e
  norm_num at e ⊢
  exact e

lemma factor_cost {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1/2) :
    1+2*x ≤ exp (3*x)*(1-x) := by
  have h := sum_le_exp_of_nonneg (by positivity : 0 ≤ 3*x) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1-x))
  have small : x^2 ≤ 1/4 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg x),sq_nonneg x]

lemma band_ratio (a : ∀ i ∈ s, Nat.Prime i)
    (big : ∀ i ∈ s, Nat.sqrt N < i) (hp : 0 < N) (size : s.card ≤ N) :
    weight s ≤ 2^9*density s := by
  have u : ∑ i ∈ s, 3*(1/(i:ℝ)) ≤ 6 := by
    rw [← mul_sum]
    linarith only [band_sum a big hp size]
  have d : 0 ≤ density s := (by positivity : 0 ≤ 1/((s.card:ℝ)+1)).trans (density_range a).1
  apply le_trans _ (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr u).trans exp_six) d)
  rw [weight,density,exp_sum,←prod_mul_distrib]
  apply prod_le_prod (by intros; positivity)
  intro i hi
  have lo : (2:ℝ) ≤ i := by exact_mod_cast (a i hi).two_le
  simpa [← mul_div_assoc] using factor_cost (by positivity : 0 ≤ 1/(i:ℝ))
    (one_div_le_one_div_of_le (by norm_num) lo)

end
end BD.Sieve
