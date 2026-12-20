import Channel.Blend

/-! The grid-shift interpolation operator, with an explicit Lipschitz
bound by comparison of the coupled products along each axis. -/
namespace Channel.Blend
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {f g : ι → ℝ} {a b : ι → ℕ} {u v C : ℝ}

lemma product_score (f g : ι → ℝ) (F : ι → Bool → Bool → ℝ) :
    (∑ x, ∑ y, joint f g x y * ∏ i, F i (x i) (y i)) =
    ∏ i, ∑ p, ∑ q, couple (f i) (g i) p q * F i p q := by
  rw [Fintype.prod_sum (κ:=fun _ => Bool)
    (fun i p => ∑ q, couple (f i) (g i) p q * F i p q)]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (κ:=fun _ => Bool)
    (fun i q => couple (f i) (g i) (x i) q * F i (x i) q)]
  simp only [joint,prod_mul_distrib]

lemma axis_score (f g : ι → ℝ) (k : ι) (F : Bool → Bool → ℝ) :
    (∑ x, ∑ y, joint f g x y * F (x k) (y k)) =
    ∑ p, ∑ q, couple (f k) (g k) p q * F p q := by
  let G (i : ι) (p q : Bool) := if i = k then F p q else 1
  have t (x y : Bits ι) : (∏ i, G i (x i) (y i)) = F (x k) (y k) := by
    rw [show (∏ i, G i (x i) (y i)) = if k ∈ univ then F (x k) (y k) else 1 from
      prod_ite_eq' univ k (fun i => F (x i) (y i)),if_pos (mem_univ _)]
  have e (i : ι) : (∑ p, ∑ q, couple (f i) (g i) p q * G i p q) =
      if i = k then ∑ p, ∑ q, couple (f i) (g i) p q * F p q else 1 := by
    by_cases h : i = k
    · simp only [G,if_pos h]
    simp only [G,if_neg h,mul_one,rows,prob_total]
  have z := product_score f g G
  simp only [t,e] at z
  exact z.trans (by rw [prod_ite_eq' univ k
    (fun i => ∑ p, ∑ q, couple (f i) (g i) p q * F p q),if_pos (mem_univ _)])

def move (a : ι → ℕ) (x : Bits ι) (i : ι) := a i + bit (x i)

def blend (F : (ι → ℕ) → ℝ) (a : ι → ℕ) (f : ι → ℝ) :=
  ∑ x, mass f x * F (move a x)

def Valid (f : ι → ℝ) := ∀ i, f i ∈ Set.Icc (0:ℝ) 1

lemma nonneg (h : Valid f) (x : Bits ι) : 0 ≤ mass f x :=
  prod_nonneg (fun _ _ => prob_nonneg (h _) _)

lemma interval (F : (ι → ℕ) → ℝ) (a : ι → ℕ) (h : Valid f)
    (t : ∀ x, F (move a x) ∈ Set.Icc u v) : blend F a f ∈ Set.Icc u v := by
  have q (z : ℝ) : ∑ x, mass f x * z = z := by rw [← sum_mul,mass_total,one_mul]
  exact ⟨(q _).symm.le.trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (t x).1
      (nonneg h _))),
    (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (t x).2 (nonneg h _))).trans_eq (q _)⟩

lemma exact_at (F : (ι → ℕ) → ℝ) (a : ι → ℕ)
    (q : ι → ℕ) (h : ∀ i j, prob (f i) j ≠ 0 → a i + bit j = q i) :
    blend F a f = F q := by
  calc
    _ = ∑ x, mass f x * F q := by
      apply sum_congr rfl
      intro x _
      by_cases t : mass f x = 0
      · rw [t,zero_mul,zero_mul]
      have g : move a x = q := funext (fun i => h i _ (fun b =>
        t (prod_eq_zero (mem_univ i) b)))
      rw [g]
    _ = _ := by rw [← sum_mul,mass_total,one_mul]

lemma left (F : (ι → ℕ) → ℝ) (a : ι → ℕ) (f g : ι → ℝ) :
    (∑ x, ∑ y, joint f g x y * F (move a x)) = blend F a f := by
  simp only [← sum_mul,joint_left,blend]

lemma right (F : (ι → ℕ) → ℝ) (b : ι → ℕ) (f g : ι → ℝ) :
    (∑ x, ∑ y, joint f g x y * F (move b y)) = blend F b g := by
  rw [sum_comm]
  simp only [← sum_mul,joint_right,blend]

lemma bound (h : Valid f) (w : Valid g) (a b : ι → ℕ) :
    (∑ x, ∑ y, joint f g x y * ∑ i, gap (move a x i) (move b y i)) =
    ∑ i, |((a i:ℝ)+f i)-((b i:ℝ)+g i)| := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact (axis_score f g i (fun p q => gap (a i+bit p) (b i+bit q))).trans
    (mean_gap _ _ (h i) (w i))

theorem estimate (F : (ι → ℕ) → ℝ)
    (l : ∀ q v, F q ≤ F v + C * ∑ i, gap (q i) (v i))
    (h : Valid f) (w : Valid g) (a b : ι → ℕ) :
    blend F a f ≤ blend F b g + C * ∑ i, |((a i:ℝ)+f i)-((b i:ℝ)+g i)| := by
  rw [← left F a f g,← right F b f g,← bound h w]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun x _ => sum_le_sum (fun y _ => ?_))
  have p : 0 ≤ joint f g x y := prod_nonneg (fun i _ => positive (h i) (w i) _ _)
  have e := mul_le_mul_of_nonneg_left (l (move a x) (move b y)) p
  rw [mul_add,mul_left_comm _ C] at e
  simpa only [mul_sum] using e

end
end Channel.Blend
