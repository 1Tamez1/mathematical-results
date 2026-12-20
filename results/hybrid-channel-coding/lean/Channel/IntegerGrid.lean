import Channel.Overlap
import Presentation.BoxResolution

/-! The infinite integral cubical grid and its finite translated
subgrids. Each factor is a vertex or the edge with a specified lower
integer endpoint. -/
namespace Channel.Lattice
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

abbrev Axis := ℤ ⊕ ℤ
abbrev Cell (k : ℕ) := Presentation.Mesh.Tuple Axis k
abbrev Origin (k : ℕ) := Presentation.Mesh.Tuple ℝ k

variable {m k : ℕ} {T : ℝ}

def axisDim : Axis → ℕ
  | .inl _ => 0
  | .inr _ => 1

def lower : Axis → ℤ := Sum.elim id id

def fitsAxis (o T : ℝ) (x : Axis) :=
  o ≤ lower x ∧ (lower x:ℝ) + axisDim x ≤ o+T

def facet : Axis → Axis → Prop
  | .inl i, .inr j => i = j ∨ i = j+1
  | _, _ => False

def shiftAxis (o : ℝ) : PathCell m → Axis
  | .inl i => .inl (⌈o⌉ + i.val)
  | .inr i => .inr (⌈o⌉ + i.val)

lemma axis_inj (o : ℝ) : Function.Injective (shiftAxis (m:=m) o) := by
  rintro (a|a) (b|b) e <;> simp [shiftAxis,Fin.ext_iff] at e ⊢ <;> exact e

lemma facet_iff (o : ℝ) (a b : PathCell m) :
    facet (shiftAxis o a) (shiftAxis o b) ↔ b ∈ touch a := by
  rcases a with a|a <;> rcases b with b|b <;>
    simp [shiftAxis,facet,touch,link,neared,Fin.ext_iff]
  constructor
  · intro h
    exact ⟨b,by omega,rfl⟩
  rintro ⟨i,u,v⟩
  omega

lemma axis_index {o : ℝ} {a : ℤ} {d : ℕ} (h : o ≤ a) (b : (a:ℝ)+d ≤ o+T) :
    ∃ j : ℕ, ⌈o⌉ + j = a ∧ j + d ≤ ⌊T⌋₊ := by
  have t := Int.ceil_le.mpr h
  let j := (a-⌈o⌉).toNat
  have e : ⌈o⌉ + (j:ℤ) = a := by unfold j; omega
  have g : (⌈o⌉:ℝ) + j = a := by exact_mod_cast e
  refine ⟨j,e,Nat.le_floor ?_⟩
  rw [Nat.cast_add]
  linarith [Int.le_ceil o]

lemma axis_range {o : ℝ} {x : Axis} (h : fitsAxis o T x) :
    ∃ a : PathCell ⌊T⌋₊, shiftAxis o a = x := by
  obtain ⟨j,e,b⟩ := axis_index h.1 h.2
  rcases x with x|x
  · exact ⟨.inl ⟨j,by simp [axisDim] at b; omega⟩,congrArg Sum.inl e⟩
  exact ⟨.inr ⟨j,b⟩,congrArg Sum.inr e⟩

def dim : {k : ℕ} → Cell k → ℕ
  | 0, _ => 0
  | _+1, (a,b) => dim a + axisDim b

def adjacent : {k : ℕ} → Cell k → Cell k → Prop
  | 0, _, _ => False
  | _+1, (a,b), (x,y) => (adjacent a x ∧ y = b) ∨ (x = a ∧ facet b y)

def fits (T : ℝ) : {k : ℕ} → Origin k → Cell k → Prop
  | 0, _, _ => True
  | _+1, (o,p), (a,b) => fits T o a ∧ fitsAxis p T b

def place (m : ℕ) : {k : ℕ} → Origin k → Box m k → Cell k
  | 0, _, _ => ()
  | _+1, (o,p), (a,b) => (place m o a,shiftAxis p b)

lemma place_inj (m : ℕ) (o : Origin k) : Function.Injective (place m o) := by
  induction k with
  | zero => rintro ⟨⟩ ⟨⟩ _; rfl
  | succ k ih =>
    rcases o with ⟨o,p⟩
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    rw [place,place,Prod.mk.injEq] at e
    exact Prod.ext (ih o e.1) (axis_inj p e.2)

lemma place_range {o : Origin k} {y : Cell k} (h : fits T o y) :
    ∃ a : Box ⌊T⌋₊ k, place ⌊T⌋₊ o a = y := by
  induction k with
  | zero => rcases y with ⟨⟩; exact ⟨(),rfl⟩
  | succ k ih =>
    rcases o with ⟨o,p⟩
    rcases y with ⟨y,z⟩
    obtain ⟨a,rfl⟩ := ih h.1
    obtain ⟨b,rfl⟩ := axis_range h.2
    exact ⟨(a,b),rfl⟩

lemma place_dim (o : Origin k) (y : Box m k) :
    dim (place m o y) = (grid m k).dim y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases o with ⟨o,p⟩
    rcases y with ⟨y,z⟩
    rw [place,dim,ih]
    rcases z with z|z <;> rfl

lemma place_adj (o : Origin k) (y z : Box m k) :
    adjacent (place m o y) (place m o z) ↔ z ∈ (grid m k).up y := by
  induction k with
  | zero => simp [adjacent,grid,point]
  | succ k ih =>
    rcases o with ⟨o,p⟩
    rcases y with ⟨x,a⟩
    rcases z with ⟨y,b⟩
    rw [place,place,adjacent,ih,facet_iff,(axis_inj p).eq_iff,(place_inj m o).eq_iff]
    change _ ↔ (y,b) ∈ both (grid m k) (line m) (x,a)
    simp only [both,mem_union,mem_product,mem_singleton]
    rfl

end
end Channel.Lattice
