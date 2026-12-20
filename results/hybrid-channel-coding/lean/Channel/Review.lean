import Channel.FullCover
import Channel.QueryTest

/-! Clipped probabilities of a finite table of tests. Rows of a linear
map may be arbitrary. In the probability application they are incidence
vectors of conjunction events. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Set Module
open scoped Classical
noncomputable section

structure Table (d s m : ℕ) where
  domain : Set (Vec d)
  compact : IsCompact domain
  convex : Convex ℝ domain
  nonempty : domain.Nonempty
  side : Vec d →ₗ[ℝ] Vec s
  prob : Vec d →ₗ[ℝ] Vec m
  floor : ℝ

namespace Table
variable {d s m : ℕ} (T : Table d s m) {x z : Vec d}
  {I J : Finset (Fin m)} {i : Fin m}

def task : Problem d s m where
  domain := T.domain
  compact := T.compact
  side := T.side
  value x i := max 0 (T.prob x i - T.floor)

def active (x : Vec d) := Finset.univ.filter (fun i => T.floor < T.prob x i)

lemma mem_active : i ∈ T.active x ↔ T.floor < T.prob x i := by
  simp [active]

def region (I : Finset (Fin m)) :=
  T.domain ∩ ⋂ i, {x | if i ∈ I then T.floor ≤ T.prob x i else T.prob x i ≤ T.floor}

lemma region_closed (I : Finset (Fin m)) : IsClosed (T.region I) := by
  refine T.compact.isClosed.inter (isClosed_iInter fun i => ?_)
  have g : Continuous (fun x => T.prob x i) :=
    (continuous_apply i).comp T.prob.continuous_of_finiteDimensional
  by_cases q : i ∈ I
  · simp only [q,if_true]
    exact isClosed_le continuous_const g
  simp only [q,if_false]
  exact isClosed_le g continuous_const

lemma region_in (a : x ∈ T.region I) :
    if i ∈ I then T.floor ≤ T.prob x i else T.prob x i ≤ T.floor :=
  mem_iInter.mp a.2 i

lemma active_subset (a : x ∈ T.region I) : T.active x ⊆ I := by
  intro i hi
  by_contra v
  have g := T.region_in (i:=i) a
  rw [if_neg v] at g
  exact ((T.mem_active.mp hi).not_ge g)

lemma active_region (a : x ∈ T.domain) : x ∈ T.region (T.active x) := by
  refine ⟨a,mem_iInter.mpr fun i => ?_⟩
  simp only [mem_setOf_eq,mem_active]
  split <;> linarith

def labels := {I : Finset (Fin m) // Full T.task (T.region I)}

instance label_finite : Fintype T.labels := by unfold labels; infer_instance

lemma cover (x) (a : x ∈ T.domain) : ∃ I : T.labels, x ∈ T.region I.val := by
  obtain ⟨I,v,h⟩ := full_cover (P:=T.task) T.convex T.region_closed
    (fun y b => ⟨_,T.active_region b⟩) a
  exact ⟨⟨I,v⟩,h⟩

instance label_nonempty : Nonempty T.labels := by
  obtain ⟨x,a⟩ := T.nonempty
  exact (T.cover x a).nonempty

def mask (I : Finset (Fin m)) : Vec m →ₗ[ℝ] Vec m where
  toFun y i := if i ∈ I then y i else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t y := by ext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def slope (I : Finset (Fin m)) := (mask I).comp T.prob

def offset (I : Finset (Fin m)) : Vec m := fun i => if i ∈ I then -T.floor else 0

lemma formula (a : x ∈ T.region I) :
    T.task.value x = T.slope I x + T.offset I := by
  ext i
  have g := T.region_in (i:=i) a
  simp only [slope,mask,offset,task,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.add_apply]
  split at g
  next v => rw [if_pos v,if_pos v,max_eq_right (by linarith),sub_eq_add_neg]
  next v => rw [if_neg v,if_neg v,max_eq_left (by linarith),add_zero]

def subdivision : Pieces T.task T.labels where
  convex := T.convex
  continuous := by
    have h := T.prob.continuous_of_finiteDimensional
    exact (continuous_pi fun i => continuous_const.max
      (((continuous_apply i).comp h).sub continuous_const)).continuousOn
  cell I := T.region I.val
  closed I := T.region_closed I.val
  subset _ := inter_subset_left
  cover := T.cover
  full I := by
    obtain ⟨x,t,h,v⟩ := I.property
    exact ⟨x,v (patch_center _ _ h.le),t,h,fun z hz n => v ⟨_,hz,n,rfl⟩⟩
  linear I := T.slope I.val
  offset I := T.offset I.val
  formula _ _ := T.formula

end Table
end
end Channel.Query
