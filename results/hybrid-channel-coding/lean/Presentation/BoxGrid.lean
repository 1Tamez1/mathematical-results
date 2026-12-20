import Presentation.BoxLineDraw

/-! Rectangular grids by Cartesian product. They have degree at most
2k and carry the explicit family of projections for each nested mesh. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

variable {p q : Fin (n+1) → Fin (n+1)}

variable {m r s : ℕ} {R : ℕ → ℕ}

def Tuple (Y : Type) : ℕ → Type
  | 0 => PUnit
  | k+1 => Tuple Y k × Y

instance tupleFintype {Y : Type} [Fintype Y] : ∀ k, Fintype (Tuple Y k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => @instFintypeProd (Tuple Y k) Y (tupleFintype k) _

instance tupleNonempty {Y : Type} [Nonempty Y] : ∀ k, Nonempty (Tuple Y k)
  | 0 => ⟨PUnit.unit⟩
  | k+1 => ⟨(Classical.choice (tupleNonempty k),Classical.arbitrary Y)⟩

def point : Cells Unit where
  dim _ := 0
  up _ := ∅
  base := {()}
  rises := by simp
  bottom := by simp
  square := by simp
  ends := by simp

def grid (n : ℕ) : ∀ k, Cells (Tuple (PathCell n) k)
  | 0 => point
  | k+1 => (grid n k).prod (line n)

lemma grid_degree (n k : ℕ) : Degree (grid n k) (2*k) := by
  induction k with
  | zero =>
    rw [grid]
    intro y
    simp [point]
  | succ k ih =>
    rw [grid,Nat.mul_succ]
    exact ih.prod (line_degree n)

lemma grid_depth (n k : ℕ) : Depth (grid n k) k := by
  induction k with
  | zero =>
    rw [grid]
    exact fun _ => le_rfl
  | succ k ih =>
    rw [grid]
    exact ih.prod (line_depth n)

def pointDraw (n : ℕ) (R : ℕ → ℕ) : Draw point R 0 n Unit where
  proj _ _ y := {y}
  sweep _ _ _ := ∅
  mark _ _ := univ
  law := by
    intro u
    constructor <;> simp [point,act,cancel]
  count := by
    intro u
    exact ⟨⟨by simp [point],by simp⟩,fun _ => le_rfl,by simp [point],by simp⟩
  basic := by simp
  after := by simp
  lift := by simp
  rare := by simp [point]
  cutoff := by simp [point]

def grids (n : ℕ) (e : Scales R m) :
    ∀ k, Draw (grid n k) R k n (Tuple (Fin m) k)
  | 0 => pointDraw n R
  | k+1 => (grids n e k).prod (oneDraw n e) e.mono

end
end Presentation.Mesh
