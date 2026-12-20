import Proof.Coding

/-! A weighted sum over prime divisors. Only primes above the current
box size need a weight. New prime divisors have defect at most one. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {B : Matrix Y Y ℤ} {T r : ℕ} {R : ℝ}

def largeSet (T : ℕ) (A : Matrix X X ℤ) := (divisors A.det).filter fun p => T < p.val
def wt (R : ℝ) (A : Matrix X X ℤ) (p : Nat.Primes) := R^(2*defect A p)
def score (T : ℕ) (R : ℝ) (A : Matrix X X ℤ) := ∑ p ∈ largeSet T A, wt R A p

lemma defect_positive {p : Nat.Primes} :
    0 < defect A p ↔ (A.det : PF p) = 0 := by
  have up := (over (PF p) A).rank_le_card_width
  rw [defect,← det_over (PF p),← not_ne_iff,det_iff_rank]
  omega

lemma in_largeSet (nz : A.det ≠ 0) {p : Nat.Primes} :
    p ∈ largeSet T A ↔ 0 < defect A p ∧ T < p.val := by
  rw [largeSet,mem_filter,mem_divisors nz,defect_positive]

lemma binary_count (b : Binary A) :
    (divisors A.det).card ≤ Fintype.card X * Fintype.card X := by
  apply (divisors_card _).trans
  simpa only [add_zero] using det_count A (k:=0) (fun i j => digit_bound (b i j) 0)

lemma largeSet_card (b : Binary A) (T : ℕ) :
    (largeSet T A).card ≤ Fintype.card X * Fintype.card X :=
  (card_filter_le _ _).trans (binary_count b)

lemma wt_nn (hr : 0 ≤ R) (A : Matrix X X ℤ) (p : Nat.Primes) : 0 ≤ wt R A p :=
  pow_nonneg hr _
lemma score_nn (hr : 0 ≤ R) (T : ℕ) (A : Matrix X X ℤ) : 0 ≤ score T R A :=
  sum_nonneg fun p _ => wt_nn hr A p

lemma add_new_primes {I : Type} (S U : Finset I) (f g : I → ℝ) (u : ℝ)
    (ng : ∀ i, 0 ≤ g i) (on : ∀ i ∈ U, i ∈ S → f i ≤ u + g i)
    (off : ∀ i ∈ U, i ∉ S → f i ≤ u) :
    ∑ i ∈ U, f i ≤ U.card * u + ∑ i ∈ S, g i := by
  apply le_trans (b:=∑ i ∈ U, (u + if i ∈ S then g i else 0))
  · apply sum_le_sum
    intro i hi
    split
    · exact on i hi (by assumption)
    rw [add_zero]; exact off i hi (by assumption)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_mem]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => ng i)) _

lemma contraction {z : ℝ} (hz : 0 ≤ z) (hr : 64 ≤ R) {x y : ℝ}
    (hx : x ≤ 16 * (z/R^4)) (hy : y ≤ 16 * (z/R^4)) :
    z/R^2 + R^2*(x+y) ≤ z/R := by
  have rp : 0 < R := by linarith
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg R)) _)
  field_simp
  nlinarith only [hz,mul_le_mul_of_nonneg_right hr hz]

lemma score_step {V W : Spaces X} {x y : X → ℤ}
    (nz : A.det ≠ 0) (hr : 2 ≤ r) (hR : 64 ≤ R)
    (up : ∀ p, defect B p ≤ defect A p + 1)
    (down : ∀ p, r ≤ defect A p → ¬miss V (defect A) r x p →
      ¬miss W (defect A) r y p → defect B p + 1 ≤ defect A p)
    (hx : bill V (defect A) r (largeSet T A) (wt R A) x ≤ 16 * (score T R A/R^4))
    (hy : bill W (defect A) r (largeSet T A) (wt R A) y ≤ 16 * (score T R A/R^4)) :
    score T R B ≤ (largeSet T B).card * R^(2*r) + score T R A/R := by
  have rp : 0 < R := by linarith
  have ro : 1 ≤ R := by linarith
  let f (p : Nat.Primes) := flag (miss V (defect A) r x p) * wt R A p
  let g (p : Nat.Primes) := flag (miss W (defect A) r y p) * wt R A p
  have nf (p) : 0 ≤ f p := mul_nonneg (flag_nn _) (wt_nn rp.le _ _)
  have ng (p) : 0 ≤ g p := mul_nonneg (flag_nn _) (wt_nn rp.le _ _)
  let charge (p) := wt R A p / R^2 + R^2 * (f p + g p)
  have nc (p) : 0 ≤ charge p :=
    add_nonneg (div_nonneg (wt_nn rp.le _ _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (add_nonneg (nf p) (ng p)))
  have total : ∑ p ∈ largeSet T A, charge p ≤ score T R A / R := by
    unfold charge
    rw [sum_add_distrib,← sum_div,← mul_sum,sum_add_distrib]
    exact contraction (score_nn rp.le T A) hR hx hy
  have one (p) (hp : r ≤ defect A p) : wt R B p ≤ charge p := by
    have big : wt R B p ≤ R^2 * wt R A p := by
      unfold wt
      rw [← pow_add]
      exact pow_le_pow_right₀ ro (by have := up p; omega)
    have miss_le (le : wt R A p ≤ f p + g p) : wt R B p ≤ charge p :=
      big.trans ((mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans
        (le_add_of_nonneg_left (div_nonneg (wt_nn rp.le _ _) (sq_nonneg _))))
    by_cases b : miss V (defect A) r x p
    · apply miss_le
      have e : f p = wt R A p := by unfold f; rw [flag_of _ b,one_mul]
      rw [e]; exact le_add_of_nonneg_right (ng _)
    by_cases c : miss W (defect A) r y p
    · apply miss_le
      have e : g p = wt R A p := by unfold g; rw [flag_of _ c,one_mul]
      rw [e]; exact le_add_of_nonneg_left (nf _)
    apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (add_nonneg (nf _) (ng _)))
    rw [le_div_iff₀ (by positivity : 0 < R^2)]
    unfold wt
    rw [← pow_add]
    exact pow_le_pow_right₀ ro (by have := down p hp b c; omega)
  apply le_trans _ (add_le_add_left total _)
  apply add_new_primes (largeSet T A) (largeSet T B) (wt R B) charge _ nc
  · intro p _ _
    by_cases e : r ≤ defect A p
    · exact (one p e).trans (le_add_of_nonneg_left (by positivity))
    exact le_add_of_le_of_nonneg (pow_le_pow_right₀ ro (by have := up p; omega)) (nc p)
  intro p hp notin
  have v := (mem_filter.mp hp).2
  have z : defect A p = 0 := Nat.eq_zero_of_not_pos
    (fun e => notin ((in_largeSet nz).mpr ⟨e,v⟩))
  exact pow_le_pow_right₀ ro (by have := up p; omega)

end
end BD
