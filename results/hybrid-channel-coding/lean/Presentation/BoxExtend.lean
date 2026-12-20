import Presentation.BoxDual

/-! A map on vertices is extended to a chain map in the target grid.
At each stage fill the image of the boundary from the image of the lower corner. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {s : ℕ} {f : Point n r → Point m k} {a b : Box n r} {z : Box m k}

def edgeSum (F : Box n r → Box m k → Bit) (a : Box n r) (z : Box m k) :=
  dual (grid n r) (fun b => F b z) a

def level (f : Point n r → Point m k) : ℕ → Box n r → Box m k → Bit
  | 0, c => atom (vert (f (left c)))
  | i+1, c => contract (f (left c)) (edgeSum (level f i) c)

def extend (f : Point n r → Point m k) (c : Box n r) := level f ((grid n r).dim c) c

lemma extend_low (f : Point n r → Point m k) (h : (grid n r).dim a = 0) :
    extend f a = atom (vert (f (left a))) := by rw [extend,h,level]

lemma extend_high (f : Point n r → Point m k) (h : (grid n r).dim a ≠ 0) :
    extend f a = contract (f (left a)) (edgeSum (extend f) a) := by
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [extend,e,level]
  congr 1
  funext z
  apply dual_ext
  intro b g
  have t := (grid n r).rises g
  rw [extend,show (grid n r).dim b=i by omega]

lemma extended_facet (p : extend f a z ≠ 0) (h : (grid n r).dim a ≠ 0) :
    ∃ b y, a ∈ (grid n r).up b ∧ y ∈ pinH (f (left a)) 1 z ∧ extend f b y ≠ 0 := by
  rw [extend_high f h] at p
  obtain ⟨y,e,q⟩ := contract_ne _ p
  obtain ⟨b,t,v⟩ := dual_ne q
  exact ⟨b,y,t,e,v⟩

lemma extended_atom (p : extend f a z ≠ 0) (h : (grid n r).dim a = 0) :
    z = vert (f (left a)) := by
  rw [extend_low f h] at p
  by_contra v
  simp [atom,Ne.symm v] at p

def UnitSteps (f : Point n r → Point m k) :=
  ∀ x y, Close 1 x y → Close 1 (f x) (f y)

lemma extended_dim {a : Box n r} {z : Box m k} (p : extend f a z ≠ 0) : (grid m k).dim z = (grid n r).dim a := by
  by_cases h : (grid n r).dim a = 0
  · rw [extended_atom p h,(grid m k).bottom (vertex_mem _),h]
  obtain ⟨b,y,t,e,v⟩ := extended_facet p h
  rw [← (pin _).one e,(grid n r).rises t,extended_dim v]
termination_by (grid n r).dim a
decreasing_by rw [(grid n r).rises t]; omega

lemma extend_close {a : Box n r} {z : Box m k} (d : UnitSteps f) (p : extend f a z ≠ 0) :
    Close ((grid n r).dim a) (f (left a)) (left z) := by
  by_cases h : (grid n r).dim a = 0
  · rw [extended_atom p h,left_vertex]
    exact Close.self _ _
  obtain ⟨b,y,t,e,v⟩ := extended_facet p h
  apply near_pin e
  have q := (d _ _ (close_face t).flip).step (extend_close d v)
  rwa [Nat.add_comm,← (grid n r).rises t] at q
termination_by (grid n r).dim a
decreasing_by rw [(grid n r).rises t]; omega

lemma extend_total (f : Point n r → Point m k) (a : Box n r) :
    ∑ y ∈ (grid m k).base, extend f a y = baseBit (grid n r) a := by
  by_cases h : (grid n r).dim a = 0
  · simp [extend_low f h,baseBit,vertex_iff.mpr h,atom,vertex_mem]
  rw [baseBit,if_neg (mt vertex_iff.mp h)]
  refine sum_eq_zero fun y u => ?_
  by_contra p
  exact h ((extended_dim p).symm.trans (vertex_iff.mp u))

end
end Presentation.Mesh
