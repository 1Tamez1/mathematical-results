import Channel.QueryFrame

/-! Reconstruction on each piece factors through the same low-dimensional
feature and the exact side information. -/
namespace Channel.Query.Pieces
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d s m r : ℕ} {P : Problem d s m} (D : Pieces P ι)

lemma factors (U : Vec m →ₗ[ℝ] Vec r)
    (inj : ∀ i, ∀ x ∈ D.residual i, U x = 0 → x = 0) (i : ι) :
    ∃ (A : Vec s × Vec r →ₗ[ℝ] Vec m) (c : Vec m),
      ∀ x ∈ D.cell i, P.value x = A (P.side x, U (P.value x)) + c := by
  let f := (P.side.prod (U.comp (D.linear i))).domRestrict (tangent P)
  let g := (D.linear i).domRestrict (tangent P)
  have incl (z) (e : f z = 0) : g z = 0 := by
    change (P.side z.val,U (D.linear i z.val)) = (0,0) at e
    exact inj i _ ⟨z.val,⟨z.property,congrArg Prod.fst e⟩,rfl⟩ (congrArg Prod.snd e)
  obtain ⟨A,h⟩ := factor_linear f g incl
  obtain ⟨b,v,_⟩ := D.full i
  refine ⟨A,P.value b - A (P.side b,U (P.value b)),fun x hx => ?_⟩
  have t := h ⟨x-b,difference_mem (D.subset i hx) (D.subset i v)⟩
  change A (P.side (x-b),U (D.linear i (x-b))) = D.linear i (x-b) at t
  have w : D.linear i (x-b) = P.value x - P.value b := by
    rw [D.formula i x hx,D.formula i b v,add_sub_add_right_eq_sub,map_sub]
  rw [map_sub P.side,w,map_sub U] at t
  change A ((P.side x,U (P.value x)) - (P.side b,U (P.value b))) = P.value x - P.value b at t
  rw [map_sub] at t
  conv_lhs => rw [← sub_add_cancel (P.value x) (P.value b),← t]
  abel

variable [Fintype ι] [Nonempty ι]

theorem chart :
    ∃ C : ℝ, 1 ≤ C ∧ Nonempty (Chart P D.rank (Fintype.card ι) C) := by
  obtain ⟨U,inj⟩ := joint_projection D.residual D.dims
  choose A c a using D.factors U inj
  let f := U ∘ P.value
  have u := U.continuous_of_finiteDimensional.comp_continuousOn D.continuous
  have b : ∀ x ∈ P.domain, ∀ y ∈ P.domain,
      dist (f x) (f y) ≤ (speed U * D.totalSpeed) * dist x y := by
    intro x hx y hy
    rw [mul_assoc]
    exact (speed_le U _ _).trans (mul_le_mul_of_nonneg_left (D.bound hx hy) (speed_nonneg _))
  obtain ⟨C,c1,⟨F⟩⟩ := frame_exists P.compact u b
  obtain ⟨index,h,g⟩ := label_exists D.cell fun i => (D.closed i).measurableSet
  let e := (Fintype.equivFin ι).symm
  let combine (j : Fin (Fintype.card ι)) (v : Vec s) (y : Vec D.rank) :=
    A (e j) (v,F.undo y) + c (e j)
  let w (i : ι) := speed (A i) * C
  have pos (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ w i :=
    mul_nonneg (speed_nonneg _) (zero_le_one.trans c1)
  have sum := Finset.sum_nonneg pos
  refine ⟨1 + ∑ i, w i,le_add_of_nonneg_right sum,⟨F.feature,index,combine,F.mem,F.nonexp,
    ?_,F.feature_meas,h,?_⟩⟩
  · intro x hx y
    let i := e (index x)
    have v : x ∈ D.cell i := g x (D.cover x hx)
    change dist (P.value x) (A i (P.side x,F.undo y) + c i) ≤ _
    rw [a i x v,dist_add_right]
    refine (speed_le (A i) _ _).trans ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (mul_le_mul_of_nonneg_left (F.accuracy x hx y) (speed_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum pos (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)) dist_nonneg
  apply measurable_from_prod_countable_right
  intro j
  change Measurable (fun z : Vec s × Vec D.rank => A (e j) (z.1,F.undo z.2) + c (e j))
  exact ((A (e j)).continuous_of_finiteDimensional.measurable.comp
    (measurable_fst.prodMk (F.undo_meas.comp measurable_snd))).add measurable_const

end
end Channel.Query.Pieces
