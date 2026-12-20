import Proof.Greedy
import Proof.Subpower

/-! The search does not need the ineffective constants from density.
Use the same finite search for all approximation exponents. -/
namespace BD.Seq
open Finset Filter Real

def candidate (n t : ℕ) :=
  let q := n / 2^t
  if 2*(summands q).length + 2 ≤ t then 2^t*q else 0

def nearest (n : ℕ) : ℕ :=
  max (2^(Nat.log 2 n)) ((range (digitsNeeded n)).sup (candidate n))

variable {n t : ℕ}

theorem nearest_spec (hn : 0 < n) :
    HadamardOrder (nearest n) ∧ 0 < nearest n ∧ nearest n ≤ n := by
  have p : 0 < 2^(Nat.log 2 n) := by positivity
  obtain ⟨t,_,e⟩ := exists_mem_eq_sup (range (digitsNeeded n))
    ⟨0,mem_range.mpr (by unfold digitsNeeded; omega)⟩ (candidate n)
  rw [nearest,e]
  rcases le_total (candidate n t) (2^(Nat.log 2 n)) with l|l
  · rw [max_eq_left l]
    exact ⟨(dyadic _).hadamard,p,Nat.pow_log_le_self _ hn.ne'⟩
  rw [max_eq_right l]
  have pc := p.trans_le l
  let q := n/2^t
  have qp : 0 < q := by
    by_contra! h
    have e' : n/2^t = 0 := Nat.eq_zero_of_le_zero h
    simp [candidate,e'] at pc
  haveI : NeZero (4*q) := ⟨by positivity⟩
  refine ⟨?_,pc,?_⟩
  · rw [candidate]
    split
    next a => exact double_to qp (summands_spec q).2.2.2.hadamard a
    next a => simp [candidate,a] at pc
  rw [candidate]
  split
  · exact Nat.mul_div_le _ _
  exact Nat.zero_le _

lemma le_nearest (l : 2^t ≤ n) (a : 2*(summands (n/2^t)).length+2 ≤ t) :
    2^t*(n/2^t) ≤ nearest n := by
  have h : t < digitsNeeded n := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) l)
  have e : candidate n t = 2^t*(n/2^t) := if_pos a
  exact e.symm.le.trans ((le_sup (f:=candidate n) (mem_range.mpr h)).trans (le_max_right _ _))

theorem nearest_dense (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n:ℝ)-nearest n ≤ C*(n:ℝ)^(1/((p+1:ℕ):ℝ)) := by
  obtain ⟨C,h⟩ := cost_bound p
  refine ⟨2^(C+1),by positivity,?_⟩
  intro n hn
  obtain ⟨t,lo,hi⟩ := power_scale hn (Nat.succ_pos p) C
  let T := 2^t
  have tp : 0 < T := by unfold T; positivity
  change (T:ℝ) ≤ _ at hi
  by_cases small : n < T
  · have v : (n:ℝ) < (T:ℝ) := by exact_mod_cast small
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (v.le.trans hi)
  let q := n/T
  have qp : 0 < q := Nat.div_pos (le_of_not_gt small) tp
  have lower : q*T ≤ n := Nat.div_mul_le_self _ _
  have upper : n < (q+1)*T := (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self _)
  let i := 2*(summands q).length+2
  have le : (2^i)^p ≤ (2^t)^p := by
    apply Nat.le_of_mul_le_mul_right _ tp
    calc
      _ ≤ (2^C*q)*T := Nat.mul_le_mul_right _ (h q qp)
      _ ≤ 2^C*n := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ lower
      _ ≤ _ := by rwa [pow_succ (2^t) p] at lo
  have it : i ≤ t := by
    by_contra! contra
    exact le.not_gt (Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by decide) contra) hp.ne')
  have b : T*q ≤ nearest n := le_nearest (le_of_not_gt small) it
  have u : (n:ℝ) < (nearest n:ℝ) + (T:ℝ) := by
    exact_mod_cast (show n < nearest n + T by linarith)
  linarith

theorem nearest_subpower (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (n:ℝ) - nearest n) =o[atTop] (fun n => (n:ℝ)^ε) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨C,_,h⟩ := nearest_dense (k+1) (by omega)
  have g : (fun n : ℕ => (n:ℝ) - nearest n) =O[atTop]
      (fun n => (n:ℝ)^(1/((k+1+1:ℕ):ℝ))) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop 1] with n hn
    have lo : (nearest n:ℝ) ≤ n := by exact_mod_cast (nearest_spec hn).2.2
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lo),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/((k+1+1:ℕ):ℝ)))] using h n hn
  apply g.trans_isLittleO
  apply smaller_power
  push_cast
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hk

end BD.Seq
