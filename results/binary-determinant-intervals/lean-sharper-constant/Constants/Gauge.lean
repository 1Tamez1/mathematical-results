import Constants.Half

/-! A rank weight for each prime after a set of rows has been exposed.
First failures are free. Only primes of the *current* determinant can
make a positive contribution at the next step. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {z : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n}

def countAt (A : Square n) (s : Finset (Fin n)) (p : Nat.Primes) :=
  finrank (PF p) (rows (PF p) A s)

def meter (z : ℝ) (n t j r : ℕ) :=
  if r + t + 1 ≤ n then z^(j-r-1)-1 else 0

def stake (z : ℝ) (t : ℕ) (A : Square n) (s : Finset (Fin n)) (p : Nat.Primes) :=
  meter z n t s.card (countAt A s p)

def gauge (z : ℝ) (t : ℕ) (A : Square n) (s : Finset (Fin n)) :=
  (n:ℝ)/2 + ∑ p ∈ divisors A.det, stake z t A s p

lemma meter_nn (hz : 1 ≤ z) (n t j r : ℕ) : 0 ≤ meter z n t j r := by
  unfold meter;split
  · exact sub_nonneg.mpr (one_le_pow₀ hz)
  exact le_rfl

lemma gauge_nn (hz : 1 ≤ z) (t : ℕ) (A : Square n) (s : Finset (Fin n)) :
    0 ≤ gauge z t A s :=
  add_nonneg (by positivity) (sum_nonneg fun _ _ => meter_nn hz _ _ _ _)

lemma meter_step {j r r' : ℕ} {hit : Prop} (hz : 1 ≤ z) (mono : r ≤ r')
    (inc : ¬hit → r'=r+1) :
    meter z n t (j+1) r' ≤ meter z n t j r +
      (z-1)*(1+meter z n t j r)*flag (r+t+1 ≤ n ∧ hit) := by
  have pos := meter_nn hz n t j r
  have v := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) (add_nonneg zero_le_one pos))
    (flag_nn (r+t+1≤n ∧ hit))
  by_cases a : r'+t+1 ≤ n
  case neg =>
    rw [show meter z n t (j+1) r'=0 by simp [meter,a]]
    exact add_nonneg pos v
  by_cases b : r < j
  case neg =>
    rw [show meter z n t (j+1) r'=0 by simp [meter,a,show j+1-r'-1=0 by omega]]
    exact add_nonneg pos v
  by_cases h : hit
  · rw [flag_of _ ⟨by omega,h⟩,mul_one]
    have w : z^(j+1-r'-1) ≤ z^(j-r-1+1) := pow_le_pow_right₀ hz (by omega)
    rw [pow_succ] at w
    simp only [meter,if_pos a,if_pos (show r+t+1≤n by omega)]
    linarith only [w]
  apply le_add_of_le_of_nonneg _ v
  have eq := inc h
  rw [eq]
  simp only [meter,if_pos (show r+1+t+1≤n by omega),
    if_pos (show r+t+1≤n by omega),Nat.succ_sub_succ_eq_sub,le_refl]

lemma paid_mem {p : Nat.Primes} (nz : A.det ≠ 0) (low : countAt A s p < s.card) :
    p ∈ divisors A.det := by
  apply (mem_divisors nz).mpr
  apply defect_positive.mp
  have t := rank_sup_le (rows (PF p) A s) (rows (PF p) A sᶜ)
  rw [←rows_union,union_compl,←rank_over] at t
  have u := rows_rank_le (K:=PF p) A sᶜ
  have := card_add_card_compl s
  unfold countAt at low
  unfold defect
  omega

lemma gauge_finish (h : 2 ≤ n) (nz : A.det ≠ 0) (hz : 1 ≤ z)
    (low : gauge z t A univ < z^t) : deficiency A t := by
  intro p
  by_contra! h'
  rw [defect,Fintype.card_fin] at h'
  have r : countAt A univ p = (over (PF p) A).rank := (rank_over _ _).symm
  have dv := paid_mem (s:=univ) (p:=p) nz (by rw [r,card_univ,Fintype.card_fin];omega)
  have w := single_le_sum (s:=divisors A.det) (f:=stake z t A univ)
    (fun p _ => meter_nn hz _ _ _ _) dv
  have u : z^t - 1 ≤ stake z t A univ p := by
    rw [stake,r,card_univ,Fintype.card_fin,meter,if_pos (by omega)]
    exact sub_le_sub_right (pow_le_pow_right₀ hz (by omega)) _
  unfold gauge at low
  linarith only [low,w,u,show (2:ℝ) ≤ n by exact_mod_cast h]

end
end BD.Optim.Flex
