import Constants.TensorBases

/-! Exact finite-interval characteristic-function moments.
The coefficient lists are computed with natural-number arithmetic. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped ComplexConjugate
variable {p T i j k d : ℕ}

def plus : List ℕ → List ℕ → List ℕ
  | [], w => w
  | w, [] => w
  | a::v, b::w => (a+b)::plus v w

def poly : List ℕ → ℂ → ℂ
  | [], _ => 0
  | a::w, z => a+z*poly w z

def segment (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => plus w (0 :: segment w n)

def hist (T : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => segment (hist T k) T

lemma eval_plus (v w : List ℕ) (z : ℂ) : poly (plus v w) z = poly v z + poly w z := by
  induction v generalizing w with
  | nil => simp [plus,poly]
  | cons a v ih =>
    cases w with
    | nil => simp [plus,poly]
    | cons b w => simp only [plus,poly,ih,Nat.cast_add];ring

def intervalSum (T : ℕ) (z : ℂ) := ∑ m ∈ range T, z^m

lemma i_succ (n : ℕ) (z : ℂ) : intervalSum (n+1) z = 1+z*intervalSum n z := by
  simp only [intervalSum,sum_range_succ',pow_succ',←mul_sum,pow_zero,add_comm]

lemma eval_segment (w : List ℕ) (n : ℕ) (z : ℂ) :
    poly (segment w n) z = intervalSum n z * poly w z := by
  induction n with
  | zero => simp [segment,poly,intervalSum]
  | succ n ih => rw [segment,eval_plus,poly,ih,i_succ];push_cast;ring

lemma eval_hist (T k : ℕ) (z : ℂ) :
    poly (hist T k) z = intervalSum T z ^ k := by
  induction k with
  | zero => simp [hist,poly]
  | succ k ih => rw [hist,eval_segment,ih,pow_succ']

lemma plus_length (v w : List ℕ) : (plus v w).length = max v.length w.length := by
  induction v generalizing w with
  | nil => simp [plus]
  | cons a v ih =>
    cases w with
    | nil => simp [plus]
    | cons b w => rw [plus,List.length_cons,ih,List.length_cons,List.length_cons];omega

lemma segment_length (v : List ℕ) (n : ℕ) (h : 0 < v.length) :
    (segment v (n+1)).length = v.length+n := by
  induction n with
  | zero => rw [segment,segment,plus_length];simp;omega
  | succ n ih =>
    rw [segment,plus_length,List.length_cons,ih];omega

theorem hist_length (pt : 0 < T) (k : ℕ) :
    (hist T k).length = k*(T-1)+1 := by
  cases T with
  | zero => omega
  | succ T =>
    induction k with
    | zero => simp [hist]
    | succ k ih =>
      rw [hist,segment_length _ _ (by omega),ih,Nat.succ_mul,Nat.add_sub_cancel]
      omega

end
end BD.Optim.Flex
