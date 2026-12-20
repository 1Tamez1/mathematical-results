import Proof.BandInduction

/-! A polynomial search length in the number of forbidden prime divisors. -/
namespace BD.Sieve
open Finset
open scoped Classical
noncomputable section

lemma ample {x L d : ℝ} (p : 2 ≤ x) (h : x^45 ≤ L) (lo : 1/x ≤ d) :
    x^42 < L*d/2 := by
  have xp : 0 < x := by linarith
  have f : 2 < x^2 := by nlinarith
  have z : x^42 * 2 * x < L := by
    apply lt_of_lt_of_le _ h
    convert mul_lt_mul_of_pos_left f (show 0 < x^43 by positivity) using 1 <;> ring
  have t : x^42 * 2 < L*(1/x) := by
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ xp]
    exact z
  exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (t.trans_le (mul_le_mul_of_nonneg_left lo ((by positivity : 0 ≤ x^45).trans h)))

theorem polynomial_window (z L : ℕ) (s : Finset ℕ) (a : ∀ i ∈ s, Nat.Prime i)
    (long : (s.card+1)^45 ≤ L) :
    ∃ x ∈ Ioc z (z+L), ∀ p ∈ s, ¬p ∣ x := by
  by_cases e : s = ∅
  · subst s
    simp at long
    exact ⟨z+1,mem_Ioc.mpr ⟨by omega,by omega⟩,by simp⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have size : (2:ℝ) ≤ s.card+1 := by exact_mod_cast (show 2 ≤ s.card+1 by omega)
  have b := ample size (show ((s.card:ℝ)+1)^45 ≤ L by exact_mod_cast long) (density_range a).1
  have h := polynomial_count s a z L 1 1 (by decide) (by simp)
  rw [Nat.cast_one,div_one,pow_one] at h
  have count : (0:ℝ) < (hits s 1 z L).card := by linarith only [b,(abs_le.mp h).1]
  obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast count : 0 < (hits s 1 z L).card)
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩

def searchBits (l : ℕ) := min (6*l^2) (45*l)

lemma short_search (l : ℕ) : searchBits l ≤ 6*l^2 := min_le_left _ _
lemma linear_search (l : ℕ) : searchBits l ≤ 45*l := min_le_right _ _

end
end BD.Sieve
