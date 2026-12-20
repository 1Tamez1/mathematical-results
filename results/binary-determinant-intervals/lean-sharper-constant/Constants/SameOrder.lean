import Constants.GapBands
import Constants.DuplexExamples
import Proof.Obstruction

/-! Same-order bounds for the two endpoints, and the obstruction
coming from the preceding maximum. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

theorem log_gaps (p : 2 ≤ n) :
    0 ≤ log (M n) - log (b n) ∧
    log (M n) - log (b n) ≤ gap n ∧ gap n ≤ 5.5*log (n:ℝ)^2 :=
  ⟨(BD.log_gaps p).1,(BD.log_gaps p).2.1,gap_bound p⟩

theorem lower_gap (p : 100 ≤ n) : log (n:ℝ)/2 - 0.93 ≤ gap n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have f := Fast.growth_log (show 99≤m by omega)
  have g : (bStar (m+1):ℝ) ≤ M m := by
    exact_mod_cast bStar_le_previous (show 1≤m by omega)
  unfold gap;rw [Nat.cast_succ]
  linarith only [f,log_le_log (star_pos (by omega)) g]

theorem distance (p : 2 ≤ n) (o : HadamardOrder k) (v : 100 ≤ k) (lo : k ≤ n+1) :
    0 ≤ log (BD.H n) - log (bStar n) ∧
    log (BD.H n) - log (bStar n) ≤ 0.75*((n:ℝ)+1-k) + 5.5*log (n:ℝ)^2 := by
  have e : k-1+1 = k := by omega
  have b := near_hadamard (show HadamardOrder (k-1+1) from e.symm ▸ o)
    (by omega) (by omega : k-1≤n)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at b
  have h := log_gaps p
  have w := log_le_log (M_pos n) (binary_upper n)
  unfold gap at h
  constructor <;> linarith

lemma half (x : 8193 ≤ log (n:ℝ)) {c : ℝ} (p : 1 ≤ c) (u : c ≤ 5.5) :
    added c n + 2 ≤ n ∧ 2 * added c n ≤ n := by
  have g := Duplex.order_large (show 8192≤log (n:ℝ) by linarith)
  have d := Fast.x5800 (show 65536 ≤ n by omega)
  have t := Nat.ceil_lt_add_one (show 0≤c*log (n:ℝ) by nlinarith)
  have e := mul_le_mul_of_nonneg_right u (show 0≤log (n:ℝ) by linarith)
  constructor <;> rw [←Nat.cast_le (α:=ℝ),added] <;> push_cast <;> linarith

lemma absorb {c : ℝ} (p : 1 ≤ (c:ℝ)) (h : 8193 ≤ log (n:ℝ)) (cnt : k+m=n)
    (z : k=added c n) (u : M m ≤ bStar n) :
    gap n ≤ c * log (n:ℝ)^2 := by
  have hn := Duplex.order_large (show 8192≤log (n:ℝ) by linarith)
  have c1 : c*log (n:ℝ) ≤ k := by rw [z];exact Nat.le_ceil _
  have f := mul_le_mul_of_nonneg_right p (show 0≤log (n:ℝ) by linarith)
  have t : (k:ℝ) ≤ c*log n+1 := by rw [z];exact (Nat.ceil_lt_add_one (by linarith)).le
  have kp : 40 ≤ k := by exact_mod_cast (show (40:ℝ)≤k by linarith)
  have a : log ((n:ℝ)+1)-log 2+0.5-log k/2 ≤ log (n:ℝ) - 1 := by
    linarith only [from40 kp,bump (show 10000≤n by omega),log_two_gt_d9]
  have b := mul_le_mul_of_nonneg_right t (show 0≤log (n:ℝ)-1 by linarith)
  linarith only [sum_cost (by omega) cnt u (by omega),b,
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) k),f]

theorem limit {ε : ℝ} (pe : 0 < ε) (x : 8193 ≤ log (n:ℝ))
    (h : 2.71/ε ≤ log (log (n:ℝ)-1)) :
    gap n ≤ (1/log 2 + ε)*log (n:ℝ)^2 := by
  have g := Duplex.order_large (show 8192≤log (n:ℝ) by linarith)
  let c := 1/log 2 + ε
  by_cases b : 5.5 ≤ c
  · exact (gap_bound (show 2≤n by omega)).trans
      (mul_le_mul_of_nonneg_right b (sq_nonneg _))
  have p : 1 ≤ c := by
    have d : 1 ≤ 1/log 2 := (le_div_iff₀ (by linarith [log_two_gt_d9] : 0<log 2)).mpr
      (by linarith [log_two_lt_d9])
    unfold c;linarith
  let m := n-added c n
  have ⟨v,q⟩ := half x p (le_of_not_ge b)
  have e : added c n + m = n := by unfold m;omega
  have pm : 2≤m := by omega
  have r : log (n:ℝ)-1 ≤ log m := by
    have s := log_le_log (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ))
      (by exact_mod_cast (show n≤2*m by omega) : (n:ℝ)≤2*m)
    rw [log_mul (by norm_num) (by exact_mod_cast (show m≠0 by omega))] at s
    linarith [log_two_lt_d9]
  have cov := Duplex.shift pe (show 8192 ≤ log (m:ℝ) by linarith)
    (h.trans (log_le_log (by linarith) r))
  exact absorb p x e rfl (back (by linarith) pm e cov)

end
end BD.Optim.Minors
