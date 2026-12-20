import Proof.CubeGains
import Proof.Deterministic

/-! A choice of the outer dimension and all rounding and storage costs. -/
namespace BD.Cube
open Real Finset Filter
noncomputable section

variable {k r n d l : ℕ}

def needed (j : ℕ) := 2^j*(j^4+1)
def level (n : ℕ) := Nat.findGreatest (fun j => needed j ≤ n) n
def width (n : ℕ) := n / 2^level n - 1
def depth (k : ℕ) := 16 * digitsNeeded k

structure Layout (n k r : ℕ) : Prop where
  lower : k^4 ≤ r
  upper : r ≤ 4*(k+1)^4
  bottom : 2^k*(r+1) ≤ n
  top : n < 2^k*(r+2)

lemma needed_large (k : ℕ) : k < needed k :=
  lt_of_lt_of_le (Nat.lt_two_pow_self (n:=k)) (Nat.le_mul_of_pos_right _ (by omega))

theorem level_grows : Tendsto level atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (needed k)] with n p
  exact Nat.le_findGreatest ((needed_large k).le.trans p) p

theorem allocation (p : 0 < n) : Layout n (level n) (width n) := by
  let k := level n
  have fit : needed k ≤ n := Nat.findGreatest_spec (P:=fun j => needed j ≤ n)
    (Nat.zero_le n) (by simpa [needed] using p)
  have short : n < needed (k+1) := by
    by_contra! h
    exact (Nat.not_lt.mpr (show k+1 ≤ k from
      Nat.le_findGreatest ((needed_large _).le.trans h) h)) (Nat.lt_succ_self k)
  have pos : 0 < 2^k := by positivity
  have lo : k^4+1 ≤ n/2^k := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  have hi : n/2^k < 2*((k+1)^4+1) := by
    rw [Nat.div_lt_iff_lt_mul pos]
    unfold needed at short
    rw [pow_succ] at short
    convert short using 1
    ring
  change Layout n k (n/2^k-1)
  have eq : n/2^k-1+1 = n/2^k := by omega
  constructor
  · omega
  · have := Nat.one_le_pow 4 (k+1) (by omega)
    omega
  · rw [eq,mul_comm]
    exact Nat.div_mul_le_self _ _
  rw [mul_comm,←Nat.div_lt_iff_lt_mul pos]
  omega

lemma depth_eventually : ∀ᶠ k : ℕ in atTop, 4*(depth k+6*(depth k)^2+1) ≤ k := by
  filter_upwards [overhead_small (show (0:ℝ) < 1/200000 by norm_num),
    eventually_ge_atTop 2] with k h p
  have c : (depth k:ℝ) ≤ 64*log (k:ℝ) := by
    rw [depth,Nat.cast_mul,Nat.cast_ofNat]
    linarith [digits_bound p]
  have x : (depth k:ℝ)^2 ≤ (64*log (k:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) c _
  have one : (1:ℝ) ≤ depth k := by
    exact_mod_cast (show 1 ≤ depth k by unfold depth digitsNeeded; omega)
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  nlinarith only [one,x,h]

lemma storage (k : ℕ) {r : ℕ} (u : r ≤ 4*(k+1)^4) :
    (r+k)*r+1 ≤ 2^depth k ∧ r+2 ≤ 2^depth k ∧ 5+8*k ≤ 2^depth k := by
  let q := 2^digitsNeeded k
  have le : k+1 ≤ q := digits_gt k
  have q2 : 2 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ digitsNeeded k by unfold digitsNeeded; omega)
  have q4 : 16 ≤ q^4 := Nat.pow_le_pow_left q2 4
  have q8 : 256 ≤ q^8 := Nat.pow_le_pow_left q2 8
  have r1 := u.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left le 4))
  have a : k ≤ q^4 := le_trans (by omega : k ≤ q) (Nat.le_self_pow (by decide) _)
  have b : (r+k)*r ≤ 5*q^4*(4*q^4) := Nat.mul_le_mul (by omega) r1
  have c : 256*q^8 ≤ q^16 := by
    rw [show 16 = 8+8 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ q8
  have eq : 2^depth k = q^16 := by rw [depth,mul_comm,pow_mul]
  have q48 : q^4 ≤ q^8 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [eq]
  rw [show 5*q^4*(4*q^4) = 20*q^8 by ring] at b
  omega

structure Ready (k : ℕ) : Prop where
  big : 2 ≤ k
  scale : 4*(depth k + 6*(depth k)^2+1) ≤ k
  tails : Tail k

theorem ready_eventually : ∀ᶠ k : ℕ in atTop, Ready k := by
  filter_upwards [eventually_ge_atTop 2,depth_eventually,tail_eventually] with k a b c
  exact ⟨a,b,c⟩

lemma Ready.short (s : Ready k) : depth k ≤ k := by
  have := s.scale
  omega

lemma Layout.log_size (b : Layout n k r) (s : Ready k) : n ≤ 2^(2*k) := by
  have h := (storage k b.upper).2.1.trans (Nat.pow_le_pow_right (by decide) s.short)
  rw [two_mul,pow_add]
  exact b.top.le.trans (Nat.mul_le_mul_left _ h)

lemma Layout.room (b : Layout n k r) (s : Ready k) : 2^k*r + 5 + 4*(2*k) ≤ n := by
  have h := (storage k b.upper).2.2.trans (Nat.pow_le_pow_right (by decide) s.short)
  have t := b.bottom
  rw [mul_add,mul_one] at t
  omega

lemma Layout.bank (b : Layout n k r) (s : Ready k) : 1 + 2^k*r ≤ 2^(2*k) := by
  have := b.room s
  exact le_trans (by omega) (b.log_size s)

lemma Layout.shape (b : Layout n k r) (s : Ready k) (p : 0 < d) (le : d ≤ r) :
    Shape k d (depth k) :=
  ⟨lt_of_lt_of_le (by decide) s.big,p,by unfold depth digitsNeeded; omega,
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_left d k) k)) 1).trans
      (storage k (le.trans b.upper)).1,by
        have := Sieve.short_search (depth k)
        have := s.scale
        omega⟩

theorem Layout.estimate (b : Layout n k r) (s : Ready k) (p : 0 < d)
    (o : HadamardOrder d) (le : d+3 ≤ r) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/(k:ℝ)) ≤
      (2:ℝ)^k * log 2 + log (bStar n:ℝ) := by
  apply finite (z:=r-(d+3)) (bits:=2*k) (b.shape s p (by omega)) o s.tails
  · rw [Nat.add_sub_of_le le]; exact b.room s
  rw [Nat.add_sub_of_le le]; exact b.bank s

end
end BD.Cube
