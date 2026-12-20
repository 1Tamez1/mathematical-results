import Proof.Box

/-! A common summable estimate for all the small-prime choices. -/
namespace BD
open Finset
open scoped Classical
noncomputable section

def below (T : ℕ) : Finset Nat.Primes := (Ico 2 (T+1)).subtype Nat.Prime
def divisors (z : ℤ) : Finset Nat.Primes := z.natAbs.primeFactors.subtype Nat.Prime

@[simp] lemma mem_below {p : Nat.Primes} {T : ℕ} : p ∈ below T ↔ p.val ≤ T := by
  rw [below,mem_subtype,mem_Ico]
  exact ⟨fun h => Nat.le_of_lt_succ h.2,fun e => ⟨p.property.two_le,Nat.lt_succ_of_le e⟩⟩

lemma divisors_card (z : ℤ) : (divisors z).card ≤ z.natAbs.primeFactors.card := by
  rw [divisors,card_subtype]
  exact card_filter_le _ _

lemma mem_divisors {p : Nat.Primes} {z : ℤ} (hz : z ≠ 0) :
    p ∈ divisors z ↔ (z : PF p) = 0 := by
  rw [divisors,mem_subtype,Nat.mem_primeFactors]
  change _ ↔ (z : ZMod p.val) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  exact ⟨fun h => h.2.1,fun e => ⟨p.property,e,Int.natAbs_ne_zero.mpr hz⟩⟩

lemma reciprocals {T : ℕ} (ht : 2 ≤ T) :
    ∑ i ∈ Ico 2 (T+1), (1/(i:ℝ))^2 ≤ 2/3 := by
  let g (i : ℕ) : ℝ := -2/(2*i-1)
  have hc (i : ℕ) (hi : i ∈ Ico 2 (T+1)) : (1/(i:ℝ))^2 ≤ g (i+1) - g i := by
    have big : (2:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    have a : (0:ℝ) < i := by linarith
    have b : (0:ℝ) < 2*i-1 := by linarith
    unfold g
    push_cast
    have c : (0:ℝ) < 2*(i+1)-1 := by linarith
    have b' : (0:ℝ) < i*2-1 := by linarith
    field_simp
    linarith
  apply (sum_le_sum hc).trans
  rw [sum_Ico_sub g (by omega)]
  have te : g (T+1) ≤ 0 := by
    have b : (2:ℝ) ≤ T := by exact_mod_cast ht
    unfold g; push_cast
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have eg : g 2 = -2/3 := by norm_num [g]
  linarith

lemma split_atom {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1/x+1/y)^2 ≤ (17/16:ℝ)^2 * (1/x)^2 + (17/y)^2 := by
  rcases le_total (16*x) y with h|h
  · have u : 1/y ≤ (1/16)*(1/x) := by field_simp; linarith
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have u : 1/x ≤ 16/y := by field_simp; linarith
  apply le_add_of_nonneg_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by field_simp; linarith) _

lemma sieve_bound {T : ℕ} [NeZero T] (ht : 65536 ≤ T) :
    ∑ p ∈ below T, atom T p.val ^ 2 ≤ 7/8 := by
  have high : (65536:ℝ) ≤ T := by exact_mod_cast ht
  have hp : (0:ℝ) < T := by linarith
  let F (i : ℕ) := (17/16:ℝ)^2 * (1/(i:ℝ))^2 + (17/(T:ℝ))^2
  calc
    _ ≤ ∑ p ∈ below T, F p.val := by
      apply sum_le_sum
      intro p _
      exact (pow_le_pow_left₀ (atom_nn _ _) (atom_le T p) 2).trans
        (split_atom (by exact_mod_cast p.property.pos) hp)
    _ ≤ ∑ i ∈ Ico 2 (T+1), F i := by
      apply le_trans (sum_subtype_eq_sum_filter (p:=Nat.Prime) (s:=Ico 2 (T+1)) F).le
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; unfold F; positivity)
    _ ≤ _ := by
      simp only [F,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico]
      have m := mul_le_mul_of_nonneg_left (reciprocals (T:=T) (by omega))
        (by positivity : 0 ≤ (17/16:ℝ)^2)
      have cnt : ((T+1-2:ℕ):ℝ) ≤ T := by exact_mod_cast (show T+1-2 ≤ T by omega)
      have e : (T:ℝ)*(17/(T:ℝ))^2 ≤ 1/16 := by field_simp; linarith
      have l := (mul_le_mul_of_nonneg_right cnt (sq_nonneg _)).trans e
      linarith

lemma pr_sieve {Ω : Type} [Fintype Ω] {T : ℕ} [NeZero T] (ht : 65536 ≤ T)
    (g : Nat.Primes → Ω → Prop) (h : ∀ p : Nat.Primes, p.val ≤ T → pr (g p) ≤ atom T p.val ^ 2) :
    pr (fun w => ∃ p : Nat.Primes, p.val ≤ T ∧ g p w) ≤ 7/8 := by
  apply le_trans _ (sieve_bound ht)
  apply le_trans _ (sum_le_sum (s:=below T) fun p hp => h p (mem_below.mp hp))
  apply pr_union
  rintro _ ⟨p,hp,e⟩
  exact ⟨p,mem_below.mpr hp,e⟩

end
end BD
