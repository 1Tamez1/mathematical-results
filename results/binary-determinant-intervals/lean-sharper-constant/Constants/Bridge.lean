import Proof.Explicit
import Proof.Hadamard
import Proof.Gap
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact-order coverage, a small-order bridge and a check of the
suggested shortcut. No large-order cutoff is used for its conclusion. -/
namespace BD.Optim
open Real Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section
variable {n m k d : ℕ}

def Covers (n m : ℕ) := ∀ d ≤ M n, Realized m d

theorem Covers.endpoint (h : Covers n m) : M n ≤ bStar m := lower_bStar h

theorem Covers.entry (h : Covers n m) {D : ℤ} (l : 0 ≤ D) (u : D ≤ (M n:ℤ)) :
    Entry m D := by
  have e : (D.toNat:ℤ) = D := Int.toNat_of_nonneg l
  exact e ▸ realized_iff.mp (h D.toNat (by omega))

theorem Covers.pad (h : Covers n m) (l : m ≤ k) : Covers n k :=
  fun d hd => (h d hd).pad l

theorem Covers.restrict (h : Covers n m) (l : k ≤ n) : Covers k m :=
  fun d hd => h d (hd.trans (M_mono l))

theorem Covers.min (h : Covers n m) (g : Covers n k) : Covers n (min m k) := by
  rcases le_total m k with l|l
  · rwa [min_eq_left l]
  rwa [min_eq_right l]

theorem M_squared (n : ℕ) : M n ^ 2 ≤ n ^ n := by
  obtain ⟨A,b,h⟩ := maximizer n
  let T := A.map (Int.castRingHom ℝ)
  have e : T.det = (A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have row (i : Fin n) : T i ⬝ᵥ T i ≤ n := by
    have unit (j : Fin n) : T i j * T i j ≤ 1 := by
      rcases b i j with u|u <;> simp [T,u]
    simpa [dotProduct] using sum_le_sum (s:=univ) (fun j _ => unit j)
  rw [← h, ← Nat.cast_le (α:=ℝ)]
  push_cast
  rw [Int.cast_natAbs,Int.cast_abs,sq_abs,← e]
  apply (hadamard_sq T).trans
  simpa using prod_le_prod (s:=univ) (fun i _ => dot_self_nonneg (T i)) (fun i _ => row i)

theorem normalized_squared (n : ℕ) : M n ^ 2 * 2^(2*n) ≤ (n+1)^(n+1) := by
  have t := sign_upper (n+1)
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _) t 2
  rw [signBound_sq,sign_binary, Nat.cast_mul, Nat.cast_pow,mul_pow, mul_comm,← pow_mul,
    Nat.mul_comm n 2] at u
  exact_mod_cast u

theorem doubling (h : 16384 ≤ n) : Covers n (2*n) := by
  intro d hd
  apply full_range (by omega)
  calc
    _ ≤ n^n * 2^(8*(2*n)) :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hd 2).trans (M_squared n))
    _ = (n*2^16)^n := by rw [mul_pow,← pow_mul,show 8*(2*n) = 16*n by omega]
    _ ≤ ((2*n)^2)^n := Nat.pow_le_pow_left (by nlinarith) n
    _ = _ := (pow_mul _ _ _).symm

theorem fixed_bridge (h : n ≤ 16384) : Covers n 32768 :=
  (doubling (n:=16384) le_rfl).restrict h

lemma log_ratio (hm : 1 ≤ log m) (h : m ≤ n) (p : 0 < m) :
    (m:ℝ)*log n ≤ n*log m := by
  have u : (0:ℝ) < m := by exact_mod_cast p
  have t : (m:ℝ) ≤ n := by exact_mod_cast h
  have g := log_le_sub_one_of_pos (div_pos (u.trans_le t) u)
  rw [log_div (u.trans_le t).ne' u.ne', le_sub_iff_add_le, le_div_iff₀ u] at g
  nlinarith only [g,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr hm)]

lemma log_from_pow {a : ℝ} (p : 0 < a) (k : ℕ) :
    k * log 2 + 1 - (2:ℝ)^k / a ≤ log a := by
  have t := log_le_sub_one_of_pos (div_pos (by positivity : 0 < (2:ℝ)^k) p)
  rw [log_div (by positivity) p.ne',log_pow] at t
  linarith

lemma log_260 : (2625:ℝ)/100 ≤ log (260000000000:ℝ) := by
  have t := log_from_pow (a:=260000000000) (by norm_num) 38
  norm_num at t
  linarith [log_two_gt_d9]

def ticks (n : ℕ) := ⌈1000000 * log (n:ℝ)⌉₊

lemma ticks_upper (h : 260000000000 ≤ n) :
    10000 * ticks n ≤ added 10000000381 n := by
  have low : (2625:ℝ)/100 ≤ log n :=
    log_260.trans (log_le_log (by norm_num) (by exact_mod_cast h))
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 1000000 * log (n:ℝ) by linarith)
  rw [← Nat.cast_le (α:=ℝ),added,ticks]
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  linarith

theorem shortcut_at (h : 16384 ≤ n) :
    Covers n (n + min n (10000 * ticks n)) := by
  have lo : 1 ≤ log n := by
    have le : (2:ℝ)^2 ≤ n := by norm_num; exact_mod_cast (show 4 ≤ n by omega)
    have t := log_le_log (by positivity) le
    rw [log_pow] at t
    push_cast at t
    linarith [log_two_lower]
  have u : 1000000 * log (n:ℝ) ≤ ticks n := Nat.le_ceil _
  rcases le_total (10000 * ticks n) n with s|s
  · rw [min_eq_right s]
    have sc : Scale n (ticks n) := by
      refine ⟨?_,s,?_⟩
      · rw [← Nat.cast_le (α:=ℝ)]
        push_cast
        linarith
      rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))]
      linarith
    exact fun _ hd => scaled_targets sc hd
  rw [min_eq_left s,←two_mul]
  exact doubling h

theorem shortcut (h : 2 ≤ n) : Covers n (n + added 10000000381 n) := by
  rcases le_total 16384 n with m|m
  · apply (shortcut_at m).pad
    apply Nat.add_le_add_left
    rcases le_total 260000000000 n with q|q
    · exact (min_le_right _ _).trans (ticks_upper q)
    apply (min_le_left _ _).trans
    have lo : 1 ≤ log n := by
      have u := log_from_pow (a:=16384) (by norm_num) 14
      norm_num at u
      apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<16384) (by exact_mod_cast m : (16384:ℝ) ≤ n))
      linarith [log_two_lower]
    have t := log_ratio lo q (by omega)
    rw [← Nat.cast_le (α:=ℝ),added]
    apply le_trans _ (Nat.le_ceil _)
    push_cast at t
    nlinarith only [lo,t, mul_le_mul_of_nonneg_left log_260 (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  apply (fixed_bridge m).pad
  have le : 32768 ≤ added 10000000381 n := by
    rw [← Nat.cast_le (α:=ℝ),added]
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    linarith [log_lower h]
  omega

end
end BD.Optim
