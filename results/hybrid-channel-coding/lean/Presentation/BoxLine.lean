import Presentation.BoxLottery

/-! The chain complex of a finite line. Vertices are indexed by 0 to n
and an edge is indexed by the smaller of its two endpoints. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

abbrev PathCell (n : ℕ) := Fin (n+1) ⊕ Fin n
abbrev node (i : Fin (n+1)) : PathCell n := Sum.inl i
abbrev link (j : Fin n) : PathCell n := Sum.inr j

def near (i : Fin (n+1)) := univ.filter (fun j : Fin n => j.castSucc = i ∨ j.succ = i)

def touch : PathCell n → Finset (PathCell n)
  | .inl i => (near i).image link
  | .inr _ => ∅

lemma neared {i : Fin (n+1)} {j : Fin n} :
    j ∈ near i ↔ j.castSucc = i ∨ j.succ = i := by simp [near]

lemma near_small (i : Fin (n+1)) : (near i).card ≤ 2 := by
  let f (j : Fin n) := j.val
  have v : (near i).card ≤ ({i.val, i.val-1} : Finset ℕ).card := by
    refine card_le_card_of_injOn f (fun a h => ?_) Fin.val_injective.injOn
    simp [f]
    rcases neared.mp h with rfl|rfl <;> simp
  exact v.trans card_le_two

lemma touch_sum (f : PathCell n → Bit) (i : Fin (n+1)) :
    act touch f (node i) = ∑ j ∈ near i, f (link j) :=
  sum_image (show Function.Injective (link (n:=n)) from Sum.inr_injective).injOn

lemma every_edge (f : Fin n → Bit) : ∑ i : Fin (n+1), ∑ j ∈ near i, f j = 0 := by
  simp only [near,sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have g : ({j.castSucc,j.succ} : Finset (Fin (n+1))) =
      univ.filter (fun i => j.castSucc = i ∨ j.succ = i) := by
    ext x
    simp [eq_comm]
  have e : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  rw [← sum_filter,← g,sum_pair e,cancel]

def line (n : ℕ) : Cells (PathCell n) where
  dim := Sum.elim (fun _ => 0) (fun _ => 1)
  up := touch
  base := univ.image node
  rises := by
    rintro (i|j) (a|b) h <;> simp [touch,link] at h
    rfl
  bottom := by
    rintro (i|j) h
    · rfl
    simp [node] at h
  square := by
    rintro f (i|j)
    · apply sum_eq_zero
      intro z h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      simp [touch]
    simp [touch]
  ends := by
    intro f
    rw [sum_image (show Function.Injective (node (n:=n)) from Sum.inl_injective).injOn]
    exact (sum_congr rfl fun i _ => touch_sum f i).trans (every_edge fun j => f (link j))

lemma line_degree (n : ℕ) : Degree (line n) 2 := by
  rintro (i|j)
  · exact card_image_le.trans (near_small i)
  simp [line,touch]

lemma line_depth (n : ℕ) : Depth (line n) 1 := by
  rintro (i|j) <;> simp [line]

end
end Presentation.Mesh
