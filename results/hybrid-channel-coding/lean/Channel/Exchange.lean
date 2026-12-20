import Presentation.BoxFill

/-! Uniform sampling in product grids, including the terminal two samples. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def mean (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

lemma mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean,sum_add_distrib,add_div]

lemma mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

lemma mean_swap (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,← sum_div,div_div]
  rw [sum_comm,mul_comm (Fintype.card Y : ℝ)]

lemma mean_prod (f : X × Y → ℝ) :
    mean f = mean (fun y => mean (fun x => f (x,y))) := by
  rw [← mean_swap]
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,
    div_div,mul_comm (Fintype.card Y : ℝ)]

lemma mean_const [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := by
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (card_pos (X:=X)).ne'

lemma mass_congr {f g : Co X} {d : ℕ} (p : ∀ s, s.length = d → f s = g s) :
    mass d f = mass d g := by
  induction d generalizing f g with
  | zero => rw [mass,mass,p _ rfl]
  | succ d ih =>
    rw [mass_next,mass_next]
    congr 1
    exact sum_congr rfl fun x _ => ih fun s h => p (x::s) (by simp [h])

lemma mass_proj [Nonempty Y] (d : ℕ) (f : Co X) :
    mass d (fun s : List (X × Y) => f (s.map Prod.fst)) = mass d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    change mean (fun xy : X × Y =>
      mass d (fun s : List (X × Y) => cone xy.1 f (s.map Prod.fst))) = _
    rw [mean_prod]
    simp only [ih,mean_const]
    rfl

lemma mass_last (d : ℕ) (f : Co X) :
    mass (d+1) f = mean (fun x => mass d (fun s => f (s ++ [x]))) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    change mean (fun y => mass (d+1) (cone y f)) = _
    conv_lhs => simp only [ih]
    rw [mean_swap]
    rfl

lemma last_pair (d : ℕ) (f : Co (X × Y)) :
    mass (d+2) f =
      mean (fun w : Y => mean (fun v : Y =>
      mean (fun z : X => mean (fun y : X =>
        mass d (fun s => f (s ++ [(y,v),(z,w)])))))) := by
  rw [mass_last,mean_prod]
  congr 1
  funext w
  rw [mean_swap]
  congr 1
  funext z
  rw [mass_last,mean_prod]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

end
end Channel.Overlap

