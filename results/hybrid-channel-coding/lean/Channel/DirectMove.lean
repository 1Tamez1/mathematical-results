import Channel.DirectPeel

/-! The consecutive-mesh homotopy on cubical cochains. -/
namespace Channel.Cubical
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap
open scoped Classical
noncomputable section

variable {n r k d : ℕ} {Y : Type} {S : Cells Y} {a : ℝ} {F : Y → Form n r}
  {P H : ℕ → Y → Finset Y}

def row (M : Y → Finset Y) (F : Y → Form n r) (y : Y) := ∑ z ∈ M y, F z

def changed (S : Cells Y) (P H : ℕ → Y → Finset Y) (F : Y → Form n r) (y : Y) :=
  row (P (S.dim y)) F y + diff (row (H (S.dim y)) F y)

lemma diff_row (M : Y → Finset Y) (F : Y → Form n r) (y : Y) :
    diff (row M F y) = row M (fun z => diff (F z)) y := diff_sum _ _

lemma Map.row_commutes (p : Map S F) (M : Y → Finset Y) (y : Y) :
    diff (row M F y) = row M (row S.up F) y := by
  rw [diff_row,show (fun z => diff (F z)) = row S.up F from funext p.commute]

lemma Map.projects (p : Map S F) (h : Motion S P H) (i : ℕ) (y : Y) :
    diff (row (P i) F y) = row S.up (row (P i) F) y := by
  rw [p.row_commutes]
  funext a
  simpa only [row,Finset.sum_apply,act] using (h.commute i (fun z => F z a) y).symm

lemma Map.sweeps (p : Map S F) (h : Motion S P H) (i : ℕ) (y : Y) :
    row S.up (row (H (i+1)) F) y + diff (row (H (i+1)) F y) =
      row (P i) F y + row (P (i+1)) F y := by
  rw [p.row_commutes]
  funext a
  simpa only [row,Finset.sum_apply,Pi.add_apply,act] using h.path i (fun z => F z a) y

lemma form_cancel (f g : Form n r) : f + (g+f) = g := by
  funext x
  simp only [Pi.add_apply,add_left_comm (f x),cancel,add_zero]

theorem Map.move (p : Map S F) (h : Motion S P H) :
    Map S (changed S P H F) := by
  constructor
  · intro y
    let i := S.dim y
    have t : (∑ z ∈ S.up y, changed S P H F z) =
        row S.up (row (P (i+1)) F) y + diff (row S.up (row (H (i+1)) F) y) := by
      rw [diff_row,row,row,← sum_add_distrib]
      apply sum_congr rfl
      intro z u
      rw [changed,S.rises u]
    have w := congrArg diff (p.sweeps h i y)
    rw [diff_add,diff_square,add_zero,diff_add] at w
    rw [t,w,← p.projects h,form_cancel,changed,diff_add,diff_square,add_zero]
  intro v
  refine Eq.trans (sum_congr rfl ?_) (p.total v)
  intro y u
  simp [changed,S.bottom u,row,h.start,h.first,diff_zero]

variable {w : Y → ℝ}

lemma change_price (h : Motion S P H) (u : Steps S P H)
    (b : ∀ y, boxNorm n r (S.dim y) (F y) ≤ w y) (y : Y) :
    boxNorm n r (S.dim y) (changed S P H F y) ≤
      (∑ z ∈ P (S.dim y) y, w z) + (2*(r:ℝ)) * ∑ z ∈ H (S.dim y) y, w z := by
  refine (box_triangle _ _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum _ F _).trans (sum_le_sum fun z t => ?_)
    rw [← u.same t]
    exact b z
  cases v : S.dim y with
  | zero =>
    simp [row,h.first,diff_zero,(box_zero_iff (0 : Form n r) 0).mpr (by simp)]
  | succ j =>
    have e : boxNorm n r j (row (H (j+1)) F y) ≤ ∑ z ∈ H (j+1) y, w z := by
      refine (norm_sum _ F _).trans (sum_le_sum fun z t => ?_)
      have f := (u.one t).trans v
      rw [← Nat.succ.inj f]
      exact b z
    refine (box_coboundary _ j).trans (mul_le_mul ?_ e (box_nonneg _ _) (by positivity))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)

end
end Channel.Cubical
