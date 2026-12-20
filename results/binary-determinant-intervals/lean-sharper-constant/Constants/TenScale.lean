import Constants.FastCaps

/-! Three passes for the rank estimate. The determinant cost is
only twice the tenth power, starting from order 65536. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}

lemma npos (h : 65536 ≤ n) : 0 < (n:ℝ) := Fast.npos h

def noise (h : 65536 ≤ n) : Rate where
  a := 4.975*log (n:ℝ)/n
  pos := div_nonneg (by linarith [base_log h]) (npos h).le
  half := by rw [←mul_div_assoc,div_le_iff₀ (npos h)]; linarith [x5800 h,base_log h]

lemma noise_eq (h : 65536 ≤ n) : (noise h).a * n = 4.975 * log (n:ℝ) := div_mul_cancel₀ _ (npos h).ne'
lemma noise_small (h : 65536 ≤ n) : 1160 * (noise h).a ≤ 1 := by
  apply le_of_mul_le_mul_right _ (npos h)
  rw [mul_assoc,noise_eq]
  linarith [x5800 h]

def firstPass (n : ℕ) := n/22+1
def secondPass (n : ℕ) := n/8+1
def widePass (n : ℕ) := n/3+1
def cut (h : 65536 ≤ n) : Fin n := ⟨65*n/100,by omega⟩
def dial (n : ℕ) := ⌈4.58 * √(log (n:ℝ))⌉₊ - 6
def deficit (n : ℕ) := dial n + 24

lemma dial_estimates (h : 65536 ≤ n) :
    4.58 * √(log (n:ℝ)) - 6 ≤ dial n ∧ (dial n:ℝ) ≤ 4.58 * √(log (n:ℝ)) - 5 ∧
    dial n ≤ n/100 ∧ (dial n:ℝ)*log 2 ≤ 0.65*log (n:ℝ) ∧
    14.5 * log (n:ℝ) + dial n + 28 ≤ (dial n:ℝ)*(dial n + 24:ℝ)*log 2 := by
  let x := log (n:ℝ)
  let y := √x
  have xx : 11.09 ≤ x := base_log h
  have yy : y^2 = x := sq_sqrt (by linarith)
  have yl : 3.33 ≤ y := by nlinarith [sqrt_nonneg x]
  have yu : 3.33*y ≤ x := by nlinarith
  have lo : 4.58*y ≤ ⌈4.58*y⌉₊ := Nat.le_ceil _
  have ge : 6 ≤ ⌈4.58*y⌉₊ := by exact_mod_cast (show (6:ℝ) ≤ ⌈4.58*y⌉₊ by linarith)
  have hi : (⌈4.58*y⌉₊:ℝ) < 4.58*y + 1 := Nat.ceil_lt_add_one (by linarith)
  have eq : (dial n:ℝ) = (⌈4.58*y⌉₊:ℝ)-6 := by
    change ((⌈4.58*y⌉₊-6:ℕ):ℝ) = _
    rw [Nat.cast_sub ge]; norm_num
  have a : 4.58*y - 6 ≤ dial n := by linarith
  have b : (dial n:ℝ) ≤ 4.58*y - 5 := by linarith
  have tl : 0 ≤ (dial n:ℝ) := by positivity
  refine ⟨a,b,?_,?_,?_⟩
  · have u : 5800*x ≤ n := x5800 h
    have d : 100*dial n ≤ n := by exact_mod_cast (show (100:ℝ)*dial n ≤ n by linarith)
    omega
  · change _ ≤ 0.65*x
    nlinarith only [b,yl,yy,sq_nonneg (y-3.33),mul_le_mul_of_nonneg_left log_two_lt_d9.le tl]
  have e : (4.58*y-6)*(4.58*y+18) ≤ (dial n:ℝ)*(dial n + 24:ℝ) :=
    mul_le_mul a (by linarith) (by linarith) tl
  have v := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (by positivity : 0 ≤ (dial n:ℝ)*(dial n + 24:ℝ))
  change 14.5*x + (dial n:ℝ) + 28 ≤ _
  nlinarith only [v,e,yy,b,yl,xx]

end
end BD.Optim.Ten
