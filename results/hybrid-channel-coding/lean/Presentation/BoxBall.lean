import Presentation.BoxExpectation

/-! Counting coordinates in a small interval. Charging one additional
copy of the marginal upper bound handles axes that are not fixed. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {x : Fin (n+1)} {v : Point n r} {s : List (Point n r)}

def width (n d : ℕ) := ((2*d+1:ℕ):ℝ) / (n+1:ℕ)

lemma width_pos (n d : ℕ) : 0 < width n d := by unfold width; positivity

def nearSet (d : ℕ) (x : Fin (n+1)) :=
  univ.filter (fun y => Gap d x y)

lemma nearSet_bound (d : ℕ) (x : Fin (n+1)) : (nearSet d x).card ≤ 2*d+1 := by
  let f (z : Fin (n+1)) := z.val+d-x.val
  rw [← card_range (2*d+1)]
  refine card_le_card_of_injOn f (fun y h => ?_) ?_
  · have := (mem_filter.mp h).2
    unfold Gap at this
    apply mem_range.mpr
    unfold f
    omega
  intro a u b z t
  have := (mem_filter.mp u).2
  have := (mem_filter.mp z).2
  unfold Gap at *
  apply Fin.ext
  unfold f at t
  omega

def indicator (d : ℕ) (x y : Fin (n+1)) : ℝ := if Gap d x y then 1 else 0

def tally (d : ℕ) (x : Fin (n+1)) : List (Fin (n+1)) → ℝ
  | [] => width n d
  | z :: s => indicator d x z + tally d x s

lemma tally_low (d : ℕ) (x : Fin (n+1)) (l : List (Fin (n+1))) :
    width n d ≤ tally d x l := by
  induction l with
  | nil => exact le_rfl
  | cons y l ih =>
    rw [tally]
    exact le_add_of_nonneg_of_le (by unfold indicator; split <;> norm_num) ih

lemma tally_hit {l : List (Fin (n+1))} {y : Fin (n+1)} (a : y ∈ l) (b : Gap d x y) :
    1 ≤ tally d x l := by
  induction l with
  | nil => simp at a
  | cons z l ih =>
    rw [tally]
    rcases List.mem_cons.mp a with e|e
    · subst z
      rw [indicator,if_pos b]
      exact le_add_of_nonneg_right ((width_pos _ _).le.trans (tally_low _ _ _))
    exact le_add_of_nonneg_of_le (by unfold indicator; split <;> norm_num) (ih e)

lemma indicator_avg (d : ℕ) (x : Fin (n+1)) :
    (∑ z, indicator d x z) / Fintype.card (Fin (n+1)) ≤ width n d := by
  rw [Fintype.card_fin,width]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e : (∑ z, indicator d x z) = ((nearSet d x).card:ℝ) := by
    simp [indicator,nearSet]
  rw [e]
  exact_mod_cast nearSet_bound d x

lemma avg_tally (d t : ℕ) (x : Fin (n+1)) :
    avg t (tally d x) ≤ (t+1:ℝ) * width n d := by
  induction t with
  | zero => simp [avg,tally]
  | succ t ih =>
    have e (z : Fin (n+1)) : avg t (shift z (tally d x)) =
        indicator d x z + avg t (tally d x) := by
      exact (avg_add t (fun _ => indicator d x z) (tally d x)).trans
        (by rw [avg_const])
    rw [avg]
    simp only [e,sum_add_distrib,add_div,sum_const,card_univ,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (card_pos (X:=Fin (n+1))).ne']
    refine (add_le_add (indicator_avg d x) ih).trans_eq ?_
    push_cast
    ring

end
end Presentation.Mesh
