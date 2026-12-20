import Presentation.BoxInequality

/-! Vertices and lower endpoints in a finite cubical grid. The metric
is measured on lower endpoints, with a separate flag for an interval. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

abbrev Point (n r : ℕ) := Tuple (Fin (n+1)) r

def atLeft : PathCell n → Fin (n+1)
  | .inl x => x
  | .inr j => j.castSucc

def left : {r : ℕ} → Box n r → Point n r
  | 0, _ => ()
  | _+1, (a,b) => (left a, atLeft b)

def vert : {r : ℕ} → Point n r → Box n r
  | 0, _ => ()
  | _+1, (a,b) => (vert a, node b)

lemma left_vertex (v : Point n r) : left (vert v) = v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases v with ⟨a,b⟩
    simp [left,vert,atLeft,node,ih]

lemma vertex_mem (v : Point n r) : vert v ∈ (grid n r).base := by
  induction r with
  | zero => exact mem_singleton_self _
  | succ r ih =>
    rcases v with ⟨a,b⟩
    exact mem_product.mpr ⟨ih a,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩

lemma vertex_iff {z : Box n r} :
    z ∈ (grid n r).base ↔ (grid n r).dim z = 0 := by
  refine ⟨fun h => (grid n r).bottom h,?_⟩
  induction r with
  | zero => exact fun _ => mem_singleton_self _
  | succ r ih =>
    rcases z with ⟨a,b⟩
    change (grid n r).dim a + (line n).dim b = 0 → _
    intro h
    obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp h
    apply mem_product.mpr
    refine ⟨ih u,?_⟩
    rcases b with b|b
    · exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
    simp [line] at v

lemma back {z : Box n r} (h : z ∈ (grid n r).base) : vert (left z) = z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases z with ⟨a,b⟩
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨c,_,rfl⟩ := mem_image.mp v
    exact Prod.ext (ih u) rfl

def Gap (d : ℕ) (u v : Fin (n+1)) := u.val ≤ v.val+d ∧ v.val ≤ u.val+d

def Close (d : ℕ) : {r : ℕ} → Point n r → Point n r → Prop
  | 0, _, _ => True
  | _+1, (a,b), (x,y) => Close d a x ∧ Gap d b y

lemma Close.self (d : ℕ) (v : Point n r) : Close d v v := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨a,b⟩
    exact ⟨ih a, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

variable {u v w : Point n r}

lemma Close.flip (a : Close d u v) : Close d v u := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases u with ⟨b,i⟩
    rcases v with ⟨c,j⟩
    rw [Close] at a
    exact ⟨ih a.1,a.2.2,a.2.1⟩

lemma Close.step (a : Close d u v) (b : Close e v w) : Close (d+e) u w := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases u with ⟨a₁,i⟩
    rcases v with ⟨b₁,j⟩
    rcases w with ⟨c₁,l⟩
    rw [Close] at a b
    refine ⟨ih a.1 b.1,?_⟩
    have := a.2; have := b.2
    unfold Gap at *
    omega

end
end Presentation.Mesh
