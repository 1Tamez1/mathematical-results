import Proof.Sparse
import Proof.Corollary

/-! No external order-existence input is needed. The elementary
construction works for each fixed positive power separately. -/
namespace BD
open Real Filter
noncomputable section

variable {n C t r : ℕ}

lemma power_scale (p : 0 < n) (hr : 0 < r) (C : ℕ) :
    ∃ t : ℕ, 2^C*n ≤ (2^t)^r ∧ ((2^t:ℕ):ℝ) ≤ 2^(C+1) * (n:ℝ)^(1/(r:ℝ)) := by
  let k := Nat.log 2 n
  let t := C+k/r+1
  have l : 2^k ≤ n := Nat.pow_log_le_self _ p.ne'
  have u : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have small : k/r*r ≤ k := Nat.div_mul_le_self k r
  have big : k < (k/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have x : C+(k+1) ≤ t*r := by
    have := Nat.le_mul_of_pos_right C hr
    unfold t
    rw [add_mul,add_mul,one_mul]
    rw [add_mul,one_mul] at big
    omega
  have y : t*r ≤ (C+1)*r + k := by
    unfold t
    rw [add_mul,add_mul,add_mul,one_mul]
    omega
  have b : (2^t)^r ≤ (2^(C+1))^r*n := by
    apply le_trans _ (Nat.mul_le_mul_left ((2^(C+1))^r) l)
    rw [←pow_mul,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) y
  refine ⟨t,?_,?_⟩
  · apply (Nat.mul_le_mul_left _ u.le).trans
    rw [←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) x
  have zr : (r:ℝ) ≠ 0 := by positivity
  have e : ((n:ℝ)^(1/(r:ℝ)))^r = (n:ℝ) := by
    rw [←rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ zr,rpow_one]
  apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
  rw [mul_pow,e]
  exact_mod_cast b

lemma double_to {q i j : ℕ} (p : 0 < q) (h : HadamardOrder (2^i*q)) (le : i ≤ j) :
    HadamardOrder (2^j*q) := by
  have z := (normalized (by positivity) (dyadic (j-i)).hadamard).mul
    (normalized (by positivity) h)
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel le] at z
  exact normalized_to_order z

theorem subpower_orders (p : ℕ) (hp : 0 < p) : DenseOrders (1 / ((p+1:ℕ):ℝ)) := by
  obtain ⟨C,h⟩ := Seq.sublinear_exponents p
  refine ⟨2^(C+1),by positivity,?_⟩
  intro n hn
  obtain ⟨t,lo,hi⟩ := power_scale hn (Nat.succ_pos p) C
  let T := 2^t
  have tp : 0 < T := by unfold T; positivity
  change (T:ℝ) ≤ _ at hi
  by_cases small : n < T
  · refine ⟨1,by simpa using (dyadic 0).hadamard,by decide,hn,?_⟩
    have v : (n:ℝ) < (T:ℝ) := by exact_mod_cast small
    linarith
  let q := n/T
  have qp : 0 < q := Nat.div_pos (le_of_not_gt small) tp
  have lower : q*T ≤ n := Nat.div_mul_le_self _ _
  have upper : n < (q+1)*T := (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self _)
  obtain ⟨i,o,b⟩ := h q qp
  have le : (2^i)^p ≤ (2^t)^p := by
    apply Nat.le_of_mul_le_mul_right _ tp
    calc
      _ ≤ (2^C*q)*T := Nat.mul_le_mul_right _ b
      _ ≤ 2^C*n := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ lower
      _ ≤ _ := by rwa [pow_succ (2^t) p] at lo
  have it : i ≤ t := by
    by_contra! contra
    exact le.not_gt (Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by decide) contra) hp.ne')
  refine ⟨T*q,double_to qp o it,Nat.mul_pos tp qp,by rwa [mul_comm],?_⟩
  have u : (n:ℝ) < ((T*q:ℕ):ℝ) + (T:ℝ) := by
    exact_mod_cast (show n < T*q+T by linarith)
  linarith

/-- Theorem C, without a gap or existence hypothesis. -/
theorem corollary_two :
    (fun n : ℕ => log (H n) - log (bStar n)) =O[atTop]
      (fun n => (n:ℝ)^((1:ℝ)/6)) := by
  simpa using (subpower_orders 5 (by decide)).comparison (by norm_num)

lemma smaller_power {a b : ℝ} (h : a < b) :
    (fun n : ℕ => (n:ℝ)^a) =o[atTop] (fun n => (n:ℝ)^b) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε ep
  have t := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually_ge_atTop (1/ε),eventually_ge_atTop 1] with n le hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply] at le
  rw [rpow_sub p,div_le_div_iff₀ ep (by positivity),one_mul,mul_comm] at le
  simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^a),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^b),mul_comm] using le

theorem subpower_comparison (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => log (H n) - log (bStar n)) =o[atTop] (fun n => (n:ℝ)^ε) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  apply ((subpower_orders (k+1) (by omega)).comparison (by positivity)).trans_isLittleO
  apply smaller_power
  push_cast
  apply lt_of_le_of_lt _ hk
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end
end BD
