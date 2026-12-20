import Proof.BandWindow
import Mathlib.Data.Int.GCD

/-! A consecutive window always containing a suitable point. -/
namespace BD.Sieve
open Finset
open scoped Classical
noncomputable section

variable {l m z L j : ℕ} {s : Finset ℕ}

lemma positive_estimate {B T x : ℝ} (hB : 2 < B) (size : 0 < T)
    (low : B^(4*l+2) ≤ T) (small : 1 ≤ x) (le : x ≤ B) :
    x^(4*l)+T/B^4*x^2 < T*(1/x) := by
  have b : 0 < B := by linarith
  have t : 0 < x := by linarith
  have h : x^(4*l) ≤ T/B^2 := by
    apply (pow_le_pow_left₀ t.le le _).trans
    rw [le_div_iff₀ (by positivity),←pow_add]
    exact low
  have h' : T/B^4*x^2 ≤ T/B^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.le le 2) (by positivity : 0 ≤ T/B^4)).trans_eq
      (by field_simp)
  apply (add_le_add h h').trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le t le) size.le)
  field_simp
  linarith

theorem window (z L : ℕ) (s : Finset ℕ) (a : ∀ i ∈ s, Nat.Prime i)
    (hl : 2 ≤ l) (card : s.card+1 ≤ 2^l) (long : 2^(6*l^2) ≤ L) :
    ∃ x ∈ Ioc z (z+L), ∀ p ∈ s, ¬p ∣ x := by
  have pos : 0 < L := (by positivity : 0 < (2:ℕ)^(6*l^2)).trans_le long
  have b : 2 < (2:ℝ)^l := by
    apply lt_of_lt_of_le (b:=(2:ℝ)^2) (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) hl
  have low : ((2:ℝ)^l)^(4*l+2) ≤ L := by
    rw [←pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show l*(4*l+2) ≤ 6*l^2 by nlinarith)).trans long
  have t := positive_estimate b (by exact_mod_cast pos : 0 < (L:ℝ)) low
    (by simp : 1 ≤ (s.card:ℝ)+1) (by exact_mod_cast card)
  have e := error s a (show 0 < 1 by decide) (by simp) z L (4*l)
  rw [Nat.cast_one,div_one,mul_comm 4 l,pow_mul (2:ℝ) l 4] at e
  have q : ((s.card:ℝ)+1)^(l*4)+L/((2:ℝ)^l)^4*weight s < L*density s := by
    rw [mul_comm l 4]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (weight_range a).2 (by positivity))) (t.trans_le
        (mul_le_mul_of_nonneg_left (density_range a).1 (by positivity)))
  have count : (0:ℝ) < (hits s 1 z L).card := by linarith only [q,(abs_le.mp e).1]
  obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast count : 0 < (hits s 1 z L).card)
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩

theorem either_window (z L : ℕ) (s : Finset ℕ) (a : ∀ i ∈ s, Nat.Prime i)
    (hl : 2 ≤ l) (card : s.card+1 ≤ 2^l) (long : 2^searchBits l ≤ L) :
    ∃ x ∈ Ioc z (z+L), ∀ p ∈ s, ¬p ∣ x := by
  rcases le_total (6*l^2) (45*l) with h|h
  · rw [searchBits,min_eq_left h] at long
    exact window z L s a hl card long
  rw [searchBits,min_eq_right h,mul_comm 45 l,pow_mul] at long
  exact polynomial_window z L s a ((Nat.pow_le_pow_left card _).trans long)

lemma coprime_window (z : ℕ) (hm : m ≠ 0) (hl : 2 ≤ l)
    (card : m.primeFactors.card+1 ≤ 2^l) (long : 2^searchBits l ≤ L) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ L ∧ m.Coprime (z+a) := by
  obtain ⟨x,hx,avoid⟩ := either_window z L m.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1)
    hl card long
  rw [mem_Ioc] at hx
  refine ⟨x-z,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le hx.1.le]
  by_contra v
  obtain ⟨p,hp,u,w⟩ := Nat.Prime.not_coprime_iff_dvd.mp v
  exact avoid p (Nat.mem_primeFactors.mpr ⟨hp,u,hm⟩) w

lemma bezout {a b : ℤ} (h : a.natAbs.Coprime b.natAbs) :
    ∃ x y : ℤ, a*x+b*y=1 := by
  refine ⟨Int.gcdA a b,Int.gcdB a b,?_⟩
  have t := Int.gcd_eq_gcd_ab a b
  rw [Int.gcd_def,h.gcd_eq_one,Int.natCast_one] at t
  exact t.symm

theorem affine {D a : ℤ} (nz : D ≠ 0) (co : a.natAbs.Coprime D.natAbs) (b : ℤ)
    (hl : 2 ≤ l) (card : D.natAbs.primeFactors.card+1 ≤ 2^l) (long : 2^searchBits l ≤ L) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ (a*(i:ℤ)+b).natAbs.Coprime D.natAbs := by
  obtain ⟨x,y,h⟩ := bezout co
  let z := (x*b % D).toNat
  have eq : (z:ℤ) = x*b-D*(x*b/D) := by
    rw [← Int.emod_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ nz)
  obtain ⟨i,u,v,r⟩ := coprime_window z (Int.natAbs_ne_zero.mpr nz) hl card long
  refine ⟨i,u,v,?_⟩
  by_contra ng
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp ng
  have dw : (p:ℤ) ∣ a*i+b := Int.natCast_dvd.mpr h1
  have dd : (p:ℤ) ∣ D := Int.natCast_dvd.mpr h2
  have pv : (p:ℤ) ∣ ((z+i:ℕ):ℤ) := by
    rw [Nat.cast_add,eq,show x*b-D*(x*b/D)+(i:ℤ) =
      x*(a*i+b)+D*(y*i-(x*b/D)) by
        have q := congrArg (fun v => v*(i:ℤ)) h
        dsimp only at q
        linarith only [q]]
    exact dvd_add (dvd_mul_of_dvd_right dw _) (dvd_mul_of_dvd_left dd _)
  have pl : p ∣ z+i := by exact_mod_cast pv
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h2,pl⟩ r


end
end BD.Sieve
