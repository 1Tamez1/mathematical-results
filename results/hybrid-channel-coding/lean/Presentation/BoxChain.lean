import Presentation.BoxMass

/-! An incidence complex over two elements. A field on its faces is a
chain map from the ordered simplex, evaluated one coefficient at a time. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

structure Cells (Y : Type*) where
  dim : Y → ℕ
  up : Y → Finset Y
  base : Finset Y
  rises : ∀ {y z}, z ∈ up y → dim z = dim y + 1
  bottom : ∀ {y}, y ∈ base → dim y = 0
  square : ∀ (f : Y → Bit) (y : Y), ∑ z ∈ up y, ∑ w ∈ up z, f w = 0
  ends : ∀ f : Y → Bit, ∑ y ∈ base, ∑ z ∈ up y, f z = 0

def faces (M : Y → Finset Y) (F : Y → Co X) (y : Y) : Co X :=
  ∑ z ∈ M y, F z

lemma faces_add (M : Y → Finset Y) (F G : Y → Co X) (y : Y) :
    faces M (F+G) y = faces M F y + faces M G y := by
  simp [faces,sum_add_distrib]

lemma cob_faces (M : Y → Finset Y) (F : Y → Co X) (y : Y) :
    cob (faces M F y) = faces M (fun z => cob (F z)) y := cob_sum _ _

lemma faces_apply (M : Y → Finset Y) (F : Y → Co X) (y : Y) (s : List X) :
    faces M F y s = ∑ z ∈ M y, F z s := sum_apply _ _ _

def Boundary (S : Cells Y) (F : Y → Co X) :=
  ∀ y, cob (F y) = faces S.up F y

def UnitMass (S : Cells Y) (F : Y → Co X) :=
  ∀ x : X, ∑ y ∈ S.base, F y [x] = 1

structure Sends (S : Cells Y) (F : Y → Co X) : Prop where
  law : Boundary S F
  total : UnitMass S F

variable {S : Cells Y} {F : Y → Co X}

lemma Cells.zero (S : Cells Y) (F : Y → Co X) (y : Y) :
    faces S.up (faces S.up F) y = 0 := by
  funext s
  simpa only [faces_apply,Pi.zero_apply] using (S.square (fun z => F z s) y)

def improve (S : Cells Y) (F G : Y → Co X) : Y → Co X :=
  fun y => F y + cob (G y) + faces S.up G y

lemma Boundary.improve (p : Boundary S F) (G : Y → Co X) :
    Boundary S (Mesh.improve S F G) := by
  intro y
  have v : Mesh.improve S F G = F + (fun z => cob (G z)) + faces S.up G := rfl
  change cob (F y + cob (G y) + faces S.up G y) = _
  rw [cob_add,cob_add,cob_twice,add_zero,p y,cob_faces,v,
    faces_add,faces_add,S.zero,add_zero]

lemma Sends.improve (p : Sends S F) {G : Y → Co X}
    (e : ∀ y ∈ S.base, G y = 0) : Sends S (Mesh.improve S F G) := by
  refine ⟨p.law.improve G,?_⟩
  intro x
  have a : ∑ y ∈ S.base, (cob (G y)) [x] = 0 :=
    sum_eq_zero fun y u => by rw [e y u,cob_zero]; rfl
  have b : ∑ y ∈ S.base, faces S.up G y [x] = 0 := by
    simpa only [faces_apply] using S.ends (fun z => G z [x])
  simp only [Mesh.improve,Pi.add_apply,sum_add_distrib,p.total x,a,b,add_zero]

end
end Presentation.Mesh
