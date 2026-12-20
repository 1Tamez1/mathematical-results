import Proof.HadamardOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The precise external hypothesis for the Hadamard comparison. The
calculation from a power-of-two multiple to gaps is included. -/
namespace BD
open Real Presentation.DetRange
noncomputable section

/-- External mathematical input, in an integer form.
Livinskyi, Asymptotic existence of Hadamard matrices (2012), Theorem 5.5.
For odd q>1 there is an exponent t with
t ≤ log₂((q-1)/2)/5 + 13. Raising 2 to five times this bound gives the
inequality below. This is a proposition and is never asserted as an axiom. -/
def Livinskyi : Prop :=
  ∀ q : ℕ, 1 < q → Odd q → ∃ t : ℕ, HadamardOrder (2^t*q) ∧ (2^t)^5 ≤ 2^64*(q-1)

variable {n t q : ℕ}

lemma Livinskyi.multiple (ext : Livinskyi) (hq : Odd q) (size : 2^64*q ≤ (2^t)^5) :
    HadamardOrder (2^t*q) := by
  by_cases h : q = 1
  · rw [h,mul_one]; exact (dyadic t).hadamard
  have p := hq.pos
  obtain ⟨i,o,b⟩ := ext q (by omega) hq
  have le : i ≤ t := by
    have r : 2^i ≤ 2^t := by
      by_contra! contra
      have u := Nat.pow_lt_pow_left contra (show 5 ≠ 0 by decide)
      omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp r
  have z := (normalized (by positivity) (dyadic (t-i)).hadamard).mul
    (normalized (by positivity) o)
  rwa [←mul_assoc,←pow_add,Nat.sub_add_cancel le,←order_iff (by positivity)] at z

lemma order_scale (p : 0 < n) :
    ∃ t : ℕ, 2^64*n ≤ (2^t)^6 ∧ (2^t)^6 ≤ 4096^6*n := by
  let k := Nat.log 2 n
  let t := k/6+12
  have l : 2^k ≤ n := Nat.pow_log_le_self _ p.ne'
  have r : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨t,?_,?_⟩
  · apply (Nat.mul_le_mul_left (2^64) r.le).trans
    rw [←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  apply le_trans _ (Nat.mul_le_mul_left (4096^6) l)
  rw [show (4096:ℕ) = 2^12 by decide,←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)

lemma scale_real (b : (2^t)^6 ≤ 4096^6*n) :
    ((2^t:ℕ):ℝ) ≤ 4096 * (n:ℝ)^((1:ℝ)/6) := by
  have e : ((n:ℝ)^((1:ℝ)/6))^6 = (n:ℝ) := by
    rw [←rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
  rw [mul_pow,e]
  exact_mod_cast b

/-- No asymptotic threshold is needed in this reduction. -/
theorem nearest_order (ext : Livinskyi) (p : 0 < n) :
    ∃ h : ℕ, HadamardOrder h ∧ 0 < h ∧ h ≤ n ∧
      (n:ℝ)-h ≤ 8192 * (n:ℝ)^((1:ℝ)/6) := by
  obtain ⟨t,lo,hi⟩ := order_scale p
  have tr := scale_real hi
  let T := 2^t
  have tp : 0 < T := by unfold T; positivity
  by_cases hn : n < T
  · refine ⟨1,by simpa using (dyadic 0).hadamard,by decide,p,?_⟩
    have w : (n:ℝ) < (T:ℝ) := by exact_mod_cast hn
    change (T:ℝ) ≤ _ at tr
    push_cast
    linarith
  let q := 2*((n/T-1)/2)+1
  have v : 1 ≤ n/T := (Nat.le_div_iff_mul_le tp).mpr (by simp; omega)
  have odd : Odd q := ⟨_,rfl⟩
  have le : T*q ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le tp).mp (by unfold q; omega)
  have diff : n < T*(q+2) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul tp).mp (by unfold q; omega)
  have small : 2^64*q ≤ (2^t)^5 := by
    apply Nat.le_of_mul_le_mul_left _ tp
    calc
      _ = 2^64*(T*q) := by ring
      _ ≤ 2^64*n := Nat.mul_le_mul_left _ le
      _ ≤ _ := by rwa [pow_succ' (2^t) 5] at lo
  refine ⟨T*q,ext.multiple odd small,Nat.mul_pos tp odd.pos,le,?_⟩
  have u : (n:ℝ) < ((T*q:ℕ):ℝ) + 2*(T:ℝ) := by
    exact_mod_cast (show n < T*q + 2*T by linarith)
  change (T:ℝ) ≤ _ at tr
  linarith

end
end BD
