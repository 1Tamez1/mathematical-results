import Constants.Joint
import Constants.Growth

/-! Parameters for the two support passes and the weighted exposure. -/
namespace BD.Optim.Fast
open Real Finset Flip
open scoped Classical
noncomputable section
variable {n s j : ℕ}

lemma base_log (h : 65536 ≤ n) : 11.09 ≤ log (n:ℝ) := by
  have hn : (2:ℝ)^16 ≤ n := by exact_mod_cast h
  have t := log_le_log (by positivity) hn
  rw [log_pow] at t
  push_cast at t
  linarith [log_two_gt_d9]

lemma x5800 (h : 65536 ≤ n) : 5800 * log (n:ℝ) ≤ n := by
  have e : log (65536:ℝ) = 16*log 2 := by rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]; norm_num
  have l : 1 ≤ log (65536:ℝ) := by linarith [log_two_gt_d9]
  have u := log_ratio (m:=65536) (by exact_mod_cast l) h (by decide)
  push_cast at u
  rw [e] at u
  nlinarith only [u,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

lemma npos (h : 65536 ≤ n) : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)

def noise (h : 65536 ≤ n) : Rate where
  a := 8*log (n:ℝ)/n
  pos := div_nonneg (by linarith [base_log h]) (npos h).le
  half := by rw [←mul_div_assoc,div_le_iff₀ (npos h)]; linarith [x5800 h,base_log h]

lemma noise_eq (h : 65536 ≤ n) : (noise h).a * n = 8 * log (n:ℝ) := div_mul_cancel₀ _ (npos h).ne'
lemma noise_small (h : 65536 ≤ n) : 720 * (noise h).a ≤ 1 := by
  apply le_of_mul_le_mul_right _ (npos h)
  rw [mul_assoc,noise_eq]
  linarith [x5800 h]

def firstPass (n : ℕ) := n/28+1
def secondPass (n : ℕ) := n/4+1
def cut (h : 65536 ≤ n) : Fin n := ⟨7*n/10,by omega⟩
def dial (n : ℕ) := ⌈5.65 * √(log (n:ℝ))⌉₊ - 5
def deficit (n : ℕ) := dial n + 18

lemma dial_estimates (h : 65536 ≤ n) :
    5.65 * √(log (n:ℝ)) - 5 ≤ dial n ∧ (dial n:ℝ) ≤ 5.65 * √(log (n:ℝ)) - 4 ∧
    dial n ≤ n/25 ∧ (dial n:ℝ)*log 2 ≤ 1*log (n:ℝ) ∧
    22 * log (n:ℝ) + dial n + 22 ≤ (dial n:ℝ)*(dial n + 18:ℝ)*log 2 := by
  let x := log (n:ℝ)
  let y := √x
  have xx : 11.09 ≤ x := base_log h
  have yy : y^2 = x := sq_sqrt (by linarith)
  have yl : 3.3 ≤ y := by nlinarith [sqrt_nonneg x]
  have yu : 3.3*y ≤ x := by nlinarith
  have lo : 5.65*y ≤ ⌈5.65*y⌉₊ := Nat.le_ceil _
  have ge : 5 ≤ ⌈5.65*y⌉₊ := by exact_mod_cast (show (5:ℝ) ≤ ⌈5.65*y⌉₊ by linarith)
  have hi : (⌈5.65*y⌉₊:ℝ) < 5.65*y + 1 := Nat.ceil_lt_add_one (by linarith)
  have eq : (dial n:ℝ) = (⌈5.65*y⌉₊:ℝ)-5 := by
    change ((⌈5.65*y⌉₊-5:ℕ):ℝ) = _
    rw [Nat.cast_sub ge]; norm_num
  have a : 5.65*y - 5 ≤ dial n := by linarith
  have b : (dial n:ℝ) ≤ 5.65*y - 4 := by linarith
  have tl : 0 ≤ (dial n:ℝ) := by positivity
  refine ⟨a,b,?_,?_,?_⟩
  · have u : 5800*x ≤ n := x5800 h
    have d : 25*dial n ≤ n := by exact_mod_cast (show (25:ℝ)*dial n ≤ n by linarith)
    omega
  · change _ ≤ 1*x
    nlinarith only [b,yl,yy,sq_nonneg (y-3.3),mul_le_mul_of_nonneg_left log_two_lt_d9.le tl]
  have e : (5.65*y-5)*(5.65*y+13) ≤ (dial n:ℝ)*(dial n + 18:ℝ) :=
    mul_le_mul a (by linarith) (by linarith) tl
  have v := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (by positivity : 0 ≤ (dial n:ℝ)*(dial n + 18:ℝ))
  change 22*x + (dial n:ℝ) + 22 ≤ _
  nlinarith only [v,e,yy,b,yl,xx]

end
end BD.Optim.Fast
