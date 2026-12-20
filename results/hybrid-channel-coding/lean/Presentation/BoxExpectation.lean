import Presentation.BoxSupport

/-! Uniform averages over ordered samples. The two projections of a
random sample in a product space are independent. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {d n r k m i j : ℕ}
variable {Z : Type*}
variable [Fintype X] [Fintype Y]

def shift (x : X) (f : List X → ℝ) := fun s => f (x::s)

def avg : ℕ → (List X → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (∑ x : X, avg n (shift x f)) / Fintype.card X

lemma avg_add (t : ℕ) (f g : List X → ℝ) : avg t (f+g) = avg t f + avg t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [avg,avg,avg]
    have a (x : X) : shift x (f+g) = shift x f + shift x g := rfl
    simp only [a,ih,sum_add_distrib,add_div]

lemma avg_sum (t : ℕ) (s : Finset ι) (f : ι → List X → ℝ) :
    avg t (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg t (f i) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [avg]
    rw [← sum_div,sum_comm (s:=s)]
    congr 1
    exact sum_congr rfl fun x _ => ih (fun i => shift x (f i))

lemma avg_scale (t : ℕ) (a : ℝ) (f : List X → ℝ) :
    avg t (fun s => a * f s) = a * avg t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    have e (x : X) : shift x (fun s => a * f s) = (fun s => a * shift x f s) := rfl
    simp only [avg,e,ih,← mul_sum,mul_div_assoc]

lemma avg_product (t : ℕ) (f : List X → ℝ) (g : List Y → ℝ) :
    avg t (fun s : List (X × Y) => f (s.map Prod.fst) * g (s.map Prod.snd)) =
      avg t f * avg t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [avg,avg,avg,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm]
    congr 1
    rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => ih (shift x f) (shift y g)

lemma mass_le_avg {n : ℕ} {u : Co X} {f : List X → ℝ}
    (p : ∀ s, 0 ≤ f s) (h : ∀ s, u s ≠ 0 → 1 ≤ f s) : mass n u ≤ avg n f := by
  induction n generalizing u f with
  | zero =>
    rw [mass,avg]
    split
    · exact p _
    next v => exact h _ v
  | succ n ih =>
    rw [mass,avg]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro x _
    exact ih (fun s => p _) (fun s => h _)

lemma avg_const [Nonempty X] (n : ℕ) (a : ℝ) :
    avg n (fun _s : List X => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg]
    have g (x : X) : avg n (shift x (fun _s => a)) = a := ih
    simp only [g,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (card_pos (X:=X)).ne'

end
end Presentation.Mesh
