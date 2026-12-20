import Proof.CoprimeCount

/-! Finite inclusion-exclusion with a remainder bounded by a product
of the factors 1 + 2/p. The depth parameter is arbitrary. -/
namespace BD.Sieve
open Finset
open scoped Classical
noncomputable section

variable {m p z L j : ℕ} {s : Finset ℕ}

lemma zero_budget (a : ∀ i ∈ s, Nat.Prime i) (hm : 0 < m) :
    |((hits s m z L).card:ℝ) - L/(m:ℝ)*density s| ≤
      1+L/(m:ℝ)*weight s := by
  have inc : hits s m z L ⊆ hits ∅ m z L := by
    intro x h
    obtain ⟨hl,hd,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl,hd,by simp⟩
  have ub : ((hits s m z L).card:ℝ) ≤ (hits ∅ m z L).card := by exact_mod_cast card_le_card inc
  obtain ⟨lo,hi⟩ := density_range a
  have lo' : 0 ≤ density s := (by positivity : 0 ≤ 1/((s.card:ℝ)+1)).trans lo
  have up : L/(m:ℝ)*density s ≤ L/(m:ℝ) := mul_le_of_le_one_right (by positivity) hi
  have hn := mul_nonneg (by positivity : 0 ≤ L/(m:ℝ)) lo'
  have w := le_mul_of_one_le_right (by positivity : 0 ≤ L/(m:ℝ)) (weight_range a).1
  have e := (abs_le.mp (raw_error (z:=z) (L:=L) hm)).2
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (hits s m z L).card]

lemma allowance (a : ℕ) (j : ℕ) :
    ((a:ℝ)+1)^(j+1)+((a:ℝ)+1)^j ≤ ((a:ℝ)+1+1)^(j+1) := by
  rw [pow_succ,pow_succ ((a:ℝ)+1+1),←mul_one (((a:ℝ)+1)^j)]
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ (a:ℝ)+1)
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) j
  nlinarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (a:ℝ)+1+1 by positivity)]

theorem error (s : Finset ℕ) (a : ∀ i ∈ s, Nat.Prime i) (hm : 0 < m)
    (free : ∀ i ∈ s, i.Coprime m) (z L j : ℕ) :
    |((hits s m z L).card:ℝ) - L/(m:ℝ)*density s| ≤
      ((s.card:ℝ)+1)^j+L/(m:ℝ)/2^j*weight s := by
  induction s using Finset.induction_on generalizing m j with
  | empty =>
    simpa [density,weight] using (raw_error (m:=m) (z:=z) (L:=L) hm).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ L/(m:ℝ)/2^j))
  | @insert p s ne ih =>
    cases j with
    | zero => simpa only [pow_zero,div_one] using zero_budget (z:=z) (L:=L) a hm
    | succ j =>
      have hp := a p (mem_insert_self _ _)
      have co := free p (mem_insert_self _ _)
      have hs : ∀ i ∈ s, Nat.Prime i := fun i h => a i (mem_insert_of_mem h)
      have fs : ∀ i ∈ s, i.Coprime m := fun i h => free i (mem_insert_of_mem h)
      have fc : ∀ i ∈ s, i.Coprime (p*m) := by
        intro i hi
        have nt : i ≠ p := by rintro rfl; contradiction
        exact ((Nat.coprime_primes (hs i hi) hp).mpr nt).mul_right (fs i hi)
      have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
      have mp : (0:ℝ) < m := by exact_mod_cast hm
      have diff : ((hits (insert p s) m z L).card:ℝ) =
          (hits s m z L).card - (hits s (p*m) z L).card := by
        apply eq_sub_iff_add_eq.mpr
        exact_mod_cast remove_prime (s:=s) (z:=z) (L:=L) co
      have ds : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert ne
      have ws : weight (insert p s) = (1+2/(p:ℝ))*weight s := prod_insert ne
      have eq : ((hits (insert p s) m z L).card:ℝ) - L/(m:ℝ)*density (insert p s) =
          ((hits s m z L).card - L/(m:ℝ)*density s) -
          ((hits s (p*m) z L).card - L/((p*m:ℕ):ℝ)*density s) := by
        rw [diff,ds,Nat.cast_mul]
        field_simp
        ring
      rw [eq,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,ws]
      apply (abs_sub _ _).trans
      apply (add_le_add (ih hs hm fs (j+1)) (ih hs (Nat.mul_pos hp.pos hm) fc j)).trans
      have union : L/(m:ℝ)/2^(j+1)*weight s + L/((p*m:ℕ):ℝ)/2^j*weight s =
          L/(m:ℝ)/2^(j+1)*((1+2/(p:ℝ))*weight s) := by
        rw [Nat.cast_mul,pow_succ]
        field_simp
      linarith only [union,allowance s.card j]

end
end BD.Sieve
