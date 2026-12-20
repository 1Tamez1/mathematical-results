import Constants.Exposure
import Constants.Growth

/-! Parameters for the two support passes and the weighted exposure. -/
namespace BD.Optim
open Real Finset Flip
open scoped Classical
noncomputable section
variable {n s j : ℕ}

lemma ln9 (h : 8192 ≤ n) : 9 ≤ log (n:ℝ) := by
  have hn : (2:ℝ)^13 ≤ n := by exact_mod_cast h
  have t := log_le_log (by positivity) hn
  rw [log_pow] at t
  push_cast at t
  linarith [log_two_gt_d9]

lemma x900 (h : 8192 ≤ n) : 900 * log (n:ℝ) ≤ n := by
  have e : log (8192:ℝ) = 13*log 2 := by rw [show (8192:ℝ) = 2^13 by norm_num,log_pow]; norm_num
  have l : 1 ≤ log (8192:ℝ) := by linarith [log_two_gt_d9]
  have u := log_ratio (m:=8192) (by exact_mod_cast l) h (by decide)
  push_cast at u
  rw [e] at u
  nlinarith only [u,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

lemma npos (h : 8192 ≤ n) : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)

def noise (h : 8192 ≤ n) : Rate where
  a := 20*log (n:ℝ)/n
  pos := div_nonneg (by linarith [ln9 h]) (npos h).le
  half := by rw [←mul_div_assoc,div_le_iff₀ (npos h)]; linarith [x900 h,ln9 h]

lemma noise_eq (h : 8192 ≤ n) : (noise h).a * n = 20 * log (n:ℝ) := div_mul_cancel₀ _ (npos h).ne'
lemma noise_small (h : 8192 ≤ n) : 45 * (noise h).a ≤ 1 := by
  apply le_of_mul_le_mul_right _ (npos h)
  rw [mul_assoc,noise_eq]
  linarith [x900 h]

def firstWidth (n : ℕ) := n/48+1
def secondWidth (n : ℕ) := n/5+1
def splitAt (h : 8192 ≤ n) : Fin n := ⟨3*n/4,by omega⟩
def dial (n : ℕ) := ⌈8.25 * √(log (n:ℝ))⌉₊ - 5
def deficit (n : ℕ) := dial n + 16

lemma dial_estimates (h : 8192 ≤ n) :
    8.25 * √(log (n:ℝ)) - 5 ≤ dial n ∧ (dial n:ℝ) ≤ 8.25 * √(log (n:ℝ)) - 4 ∧
    dial n ≤ n/25 ∧ (dial n:ℝ)*log 2 ≤ 2*log (n:ℝ) ∧
    47 * log (n:ℝ) + dial n + 20 ≤ (dial n:ℝ)*(dial n + 16:ℝ)*log 2 := by
  let x := log (n:ℝ)
  let y := √x
  have xx : 9 ≤ x := ln9 h
  have yy : y^2 = x := sq_sqrt (by linarith)
  have yl : 3 ≤ y := by nlinarith [sqrt_nonneg x]
  have yu : 3*y ≤ x := by nlinarith
  have lo : 8.25*y ≤ ⌈8.25*y⌉₊ := Nat.le_ceil _
  have ge : 5 ≤ ⌈8.25*y⌉₊ := by exact_mod_cast (show (5:ℝ) ≤ ⌈8.25*y⌉₊ by linarith)
  have hi : (⌈8.25*y⌉₊:ℝ) < 8.25*y + 1 := Nat.ceil_lt_add_one (by linarith)
  have eq : (dial n:ℝ) = (⌈8.25*y⌉₊:ℝ)-5 := by
    change ((⌈8.25*y⌉₊-5:ℕ):ℝ) = _
    rw [Nat.cast_sub ge]; norm_num
  have a : 8.25*y - 5 ≤ dial n := by linarith
  have b : (dial n:ℝ) ≤ 8.25*y - 4 := by linarith
  have tl : 0 ≤ (dial n:ℝ) := by positivity
  refine ⟨a,b,?_,?_,?_⟩
  · have u : 900*x ≤ n := x900 h
    have d : 25*dial n ≤ n := by exact_mod_cast (show (25:ℝ)*dial n ≤ n by linarith)
    omega
  · change _ ≤ 2*x
    nlinarith only [b,yu,mul_le_mul_of_nonneg_left log_two_lt_d9.le tl,xx]
  have e : (8.25*y-5)*(8.25*y+11) ≤ (dial n:ℝ)*(dial n + 16:ℝ) :=
    mul_le_mul a (by linarith) (by linarith) tl
  have v := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (by positivity : 0 ≤ (dial n:ℝ)*(dial n + 16:ℝ))
  change 47*x + (dial n:ℝ) + 20 ≤ _
  nlinarith only [v,e,yy,b,yl,xx]

lemma choose_raw (h : 8192 ≤ n) (s : ℕ) :
    (n.choose s : ℝ) ≤ exp (s*log (n:ℝ)) := by
  rw [exp_nat_mul,exp_log (npos h)]
  exact_mod_cast Nat.choose_le_pow n s

lemma choose_bar (hs : s ≤ n) {a b : ℝ} (pa : 0 < a) (ha : a ≤ exp b) :
    (n.choose s : ℝ) ≤ exp ((n:ℝ)/a+s*b) := by
  have term : (1 / a)^s * 1^(n-s) * n.choose s ≤ (1/a+1)^n := by
    rw [add_pow]
    exact single_le_sum (f:=fun i => (1/a)^i * 1^(n-i) * n.choose i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  have ml := mul_le_mul_of_nonneg_right term (by positivity : 0 ≤ a^s)
  rw [one_pow,mul_one,mul_right_comm,← mul_pow,one_div,inv_mul_cancel₀ pa.ne',
    one_pow,one_mul] at ml
  apply ml.trans
  rw [exp_add]
  apply mul_le_mul _ (pow_to_exp pa.le ha s) (by positivity) (exp_pos _).le
  rw [div_eq_mul_inv]
  exact pow_to_exp (by positivity) (add_one_le_exp a⁻¹) n

lemma fortyEight : (48:ℝ) ≤ exp 4 := by
  rw [← log_le_iff_le_exp (by norm_num)]
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
  have eq : (48:ℝ) = 3/4*2^6 := by norm_num
  rw [eq,log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith [log_two_lt_d9]

lemma four : (4:ℝ) ≤ exp 1.4 := by
  rw [← log_le_iff_le_exp (by norm_num), show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith [log_two_lt_d9]

end
end BD.Optim
