import Constants.SmallBall

/-! Mixture of nested centered intervals, with exact weight totals. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}

def layer (k i : ℕ) := ((2*k).choose i:ℝ) -
  (if i=0 then 0 else ((2*k).choose (i-1):ℝ))
def shell (k i : ℕ) := Icc i (2*k-i)
def length (k i : ℕ) := ((shell k i).card:ℝ)

lemma layer_nn (h : i ≤ k) : 0 ≤ layer k i := by
  unfold layer;split
  · simp
  exact sub_nonneg.mpr (by exact_mod_cast choose_rise (Nat.sub_le _ _) h)

lemma levels (k a : ℕ) : ∑ i ∈ range (a+1), layer k i = ((2*k).choose a:ℝ) := by
  induction a with
  | zero => simp [layer]
  | succ a ih =>
    rw [sum_range_succ,ih,layer,if_neg (by omega),Nat.add_sub_cancel]
    ring

lemma layer_sum (k : ℕ) : ∑ i ∈ range (k+1), layer k i = (Nat.centralBinom k:ℝ) := levels _ _

lemma mix (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (k+1), layer k i * (∑ j ∈ shell k i, f j) =
    ∑ j ∈ range (2*k+1), ((2*k).choose j:ℝ) * f j := by
  have slice (i : ℕ) :
      ∑ j ∈ shell k i, f j = ∑ j ∈ range (2*k+1), if j ∈ shell k i then f j else 0 := by
    rw [←sum_filter]
    congr 1;ext j
    simp [shell];omega
  simp_rw [slice,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [mul_ite,mul_zero]
  rw [←sum_filter,←sum_mul]
  congr 1
  have eq : (range (k+1)).filter (fun i => j ∈ shell k i) =
      range (min j (2*k-j)+1) := by ext i;simp [shell];omega
  rw [eq,levels]
  rcases le_total j (2*k-j) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.choose_symm (by omega)]

lemma width_sum (k : ℕ) : ∑ i ∈ range (k+1), layer k i * length k i = (4:ℝ)^k := by
  have e := mix k (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [←Nat.cast_sum,Nat.sum_range_choose,pow_mul] at e
  simpa [length] using e


lemma next (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1+1), ((n+1).choose i:ℝ)*f i =
      ∑ i ∈ range (n+1), (n.choose i:ℝ)*(f i+f (i+1)) := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ' (n:=n+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
  have e : ∑ i ∈ range (n+1), (n.choose (i+1):ℝ)*f (i+1) + (n.choose 0:ℝ)*f 0 =
      ∑ i ∈ range (n+1), (n.choose i:ℝ)*f i := by
    have e := sum_range_succ' (fun i => (n.choose i:ℝ)*f i) (n+1)
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n < n+1),Nat.cast_zero,
      zero_mul,add_zero] at e
    exact e.symm
  simp only [Nat.choose_zero_right,Nat.cast_one] at *
  linarith only [e]

lemma variance (n : ℕ) :
    ∑ i ∈ range (n+1), (n.choose i:ℝ)*(2*(i:ℝ)-n)^2 = n*(2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [next]
    have eq (i : ℕ) : (2*(i:ℝ)-↑(n+1:ℕ))^2 + (2*(↑(i+1:ℕ):ℝ)-↑(n+1:ℕ))^2 =
        2*(2*(i:ℝ)-n)^2 + 2 := by push_cast;ring
    simp_rw [eq,mul_add,←mul_assoc,mul_right_comm (↑(n.choose _):ℝ) (2:ℝ)]
    rw [sum_add_distrib,←sum_mul,ih,←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,pow_succ]
    push_cast;ring

def sample (k i : ℕ) := 3*(2*(i:ℝ)-2*k)^2+1

lemma cube_total (k : ℕ) :
    ∑ i ∈ range (2*k+1), ((2*k).choose i:ℝ)*sample k i = (6*k+1:ℝ)*4^k := by
  have v := variance (2*k)
  have w : ∑ i ∈ range (2*k+1), ((2*k).choose i:ℝ) = 4^k := by
    rw [←Nat.cast_sum,Nat.sum_range_choose,pow_mul];norm_num
  have e : (2:ℝ)^(2*k) = 4^k := by rw [pow_mul];norm_num
  rw [e] at v;push_cast at v
  unfold sample
  simp only [mul_add,mul_one,sum_add_distrib,mul_left_comm _ (3:ℝ),←mul_sum]
  linarith only [v,w]



lemma radii (k j : ℕ) (h : j ≤ k) :
    ∑ i ∈ Icc (k-j) (k+j), sample k i = (2*j+1:ℝ)^3 := by
  induction j with
  | zero => simp [sample]
  | succ j ih =>
    have e : Icc (k-(j+1)) (k+(j+1)) =
        insert (k-(j+1)) (insert (k+(j+1)) (Icc (k-j) (k+j))) := by ext;simp;omega
    rw [e,sum_insert (by simp;omega),sum_insert (by simp),ih (by omega)]
    unfold sample
    rw [Nat.cast_sub h]
    push_cast;ring

lemma shell_cube (k i : ℕ) (e : i ≤ k) :
    ∑ j ∈ shell k i, sample k j = length k i ^ 3 := by
  have eq : shell k i = Icc (k-(k-i)) (k+(k-i)) := by
    unfold shell;congr 1 <;> omega
  have sz : (shell k i).card = 2*(k-i)+1 := by unfold shell;rw [Nat.card_Icc];omega
  unfold length;rw [sz,eq,radii _ _ (by omega)]
  push_cast;rfl

lemma third (k : ℕ) :
    ∑ i ∈ range (k+1), layer k i * length k i ^ 3 = (6*k+1:ℝ)*4^k := by
  rw [←cube_total,←mix]
  exact sum_congr rfl fun i hi => by rw [shell_cube _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma square_cost {R : ℝ} (pos : 0 < R) (h : 6*k+1 ≤ R^2) :
    ∑ i ∈ range (k+1), layer k i * length k i ^ 2 ≤ R*4^k := by
  have cmp (i) (hi : i ∈ range (k+1)) :
      2*R * (layer k i * length k i ^ 2) ≤ layer k i * length k i ^ 3 +
        R^2 * (layer k i * length k i) := by
    have l := layer_nn (Nat.le_of_lt_succ (mem_range.mp hi))
    have p : 0 ≤ length k i := by unfold length;positivity
    linarith only [mul_nonneg (mul_nonneg l p) (sq_nonneg (length k i - R))]
  have q := sum_le_sum cmp
  rw [sum_add_distrib,←mul_sum,←mul_sum,third,width_sum] at q
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R)
  linarith only [q,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4:ℝ)^k)]


end
end BD.Optim.Duplex
