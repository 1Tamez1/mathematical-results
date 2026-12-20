import Proof.CubeCertificate

/-! A larger inner order in the ordered-subset construction. All dimensions
and the certificate for a proposed inner Hadamard order are integers. -/
namespace BD.Cube.Power
open Real Finset Filter

def scale (n : ℕ) := Nat.log 2 n / 10000
def outer (n : ℕ) := Nat.log 2 n - (52*scale n+1)
def width (n : ℕ) := n / 2^outer n - 1
def endpoint (n d : ℕ) := certificate (outer n) d (53*scale n)

structure Plan (n h k r : ℕ) : Prop where
  large : 32 ≤ h
  many : 9947*h ≤ k
  small : 16*k ≤ 2^h
  lower : (2^h)^52 ≤ r
  upper : r ≤ 4*(2^h)^52
  bottom : 2^k*(r+1) ≤ n
  top : n < 2^k*(r+2)
  limit : n ≤ 2^(10000*(h+1))

variable {n h k r d : ℕ}

lemma power_room (hh : 32 ≤ h) : 160000*(h+1) ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih => rw [pow_succ]; omega

lemma divide {w : ℕ} (a : 2^w ≤ n) (b : n < 2^(w+1)) (e : w = k+(52*h+1)) :
    let r := n / 2^k - 1
    (2^h)^52 ≤ r ∧ r ≤ 4*(2^h)^52 ∧ 2^k*(r+1) ≤ n ∧ n < 2^k*(r+2) := by
  let R := (2^h)^52
  have rp : 1 ≤ R := Nat.one_le_pow _ _ (by positivity)
  have kp : 0 < 2^k := by positivity
  have l : R*2 ≤ n/2^k := by
    rw [Nat.le_div_iff_mul_le kp]
    rw [e,pow_add,pow_succ,mul_comm 52 h,pow_mul] at a
    rwa [mul_comm]
  have u : n/2^k < 4*R := by
    rw [Nat.div_lt_iff_lt_mul kp]
    rw [e,add_assoc,pow_add,pow_succ,pow_succ,mul_comm 52 h,pow_mul] at b
    convert b using 1
    unfold R
    ring
  change R ≤ n/2^k-1 ∧ n/2^k-1 ≤ 4*R ∧ _
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [mul_comm,←Nat.le_div_iff_mul_le kp]; omega
  rw [mul_comm,←Nat.div_lt_iff_lt_mul kp]; omega

theorem allocation (pn : 0 < n) (p : 32 ≤ scale n) :
    Plan n (scale n) (outer n) (width n) := by
  let w := Nat.log 2 n
  have first : 10000*scale n ≤ w := Nat.mul_div_le w _
  have last : w < 10000*(scale n+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)).mp (Nat.lt_succ_self _)
  have e : w = outer n + (52*scale n+1) := by
    unfold outer; unfold w at *; omega
  have b : n < 2^(w+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨lo,hi,x,y⟩ := divide (Nat.pow_log_le_self _ pn.ne') b e
  exact ⟨p,by omega,le_trans (by omega) (power_room p),lo,hi,x,y,
    b.le.trans (Nat.pow_le_pow_right (by decide) last)⟩

lemma scale_ge {j : ℕ} (p : 2^(10000*j) ≤ n) : j ≤ scale n := by
  unfold scale
  rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
  exact Nat.le_log_of_pow_le (by decide) (x:=10000*j) p

def start := (2:ℕ)^(10000*32)

lemma threshold (p : start ≤ n) : 32 ≤ scale n := scale_ge (j:=32) p

lemma Plan.kbig (b : Plan n h k r) : 2 ≤ k := by
  have := b.many
  have := b.large
  omega

lemma Plan.wide (b : Plan n h k r) : 16 ≤ r := by
  have ht : 4 ≤ h*52 := by have := b.large; omega
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  rw [pow_mul] at a
  exact a.trans b.lower

lemma Plan.reserve (b : Plan n h k r) : 5+8*k ≤ 2^k := by
  have := b.kbig
  have lo : h ≤ k := by have := b.many; omega
  exact le_trans (by omega : 5+8*k ≤ 16*k)
    (b.small.trans (Nat.pow_le_pow_right (by decide) lo))

lemma Plan.room (b : Plan n h k r) : 2^k*r+5+4*(2*k) ≤ n := by
  have t := b.bottom
  rw [mul_add,mul_one] at t
  have := b.reserve
  omega

lemma Plan.log_size (b : Plan n h k r) : n ≤ 2^(2*k) := by
  have lim : 10000*(h+1) ≤ 2*k := by
    have := b.many
    have := b.large
    omega
  exact b.limit.trans (Nat.pow_le_pow_right (by decide) lim)

lemma Plan.bank (b : Plan n h k r) : 1 + 2^k*r ≤ 2^(2*k) := by
  have := b.room
  exact le_trans (by omega) b.log_size

end BD.Cube.Power
