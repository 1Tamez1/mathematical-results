import Channel.Problem
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A single projection separates each of finitely many residual
subspaces. The proof chooses its rows successively over the infinite
field of reals. No generic determinant assumption is needed. -/
namespace Channel.Query
open Module
open scoped Classical
noncomputable section

variable {ι : Type} [Finite ι] {d m r : ℕ}

lemma common_row (U : ι → Submodule ℝ (Vec m)) :
    ∃ p : Vec m →ₗ[ℝ] ℝ, ∀ i, U i ≠ ⊥ → ∃ x ∈ U i, p x ≠ 0 := by
  let I := {i : ι // U i ≠ ⊥}
  have e (i : I) := Submodule.exists_mem_ne_zero_of_ne_bot i.property
  choose v h z using e
  have g (i : I) : ∃ f : Dual ℝ (Vec m), Dual.eval ℝ (Vec m) (v i) f ≠ 0 := by
    obtain ⟨j,a⟩ := Function.ne_iff.mp (z i)
    exact ⟨LinearMap.proj j,a⟩
  obtain ⟨p,hp⟩ := Dual.exists_forall_ne_zero_of_forall_exists _ g
  exact ⟨p,fun i u => ⟨_,h ⟨i,u⟩,hp ⟨i,u⟩⟩⟩

lemma lower_dimension (U : Submodule ℝ (Vec m)) (p : Vec m →ₗ[ℝ] ℝ)
    (q : finrank ℝ U ≤ r+1) (e : U ≠ ⊥ → ∃ x ∈ U, p x ≠ 0) :
    finrank ℝ ↥(U ⊓ LinearMap.ker p) ≤ r := by
  by_cases h : U = ⊥
  · rw [h,bot_inf_eq,Submodule.finrank_eq_zero.mpr rfl]
    omega
  obtain ⟨x,g,w⟩ := e h
  have t : U ⊓ LinearMap.ker p < U := lt_of_le_not_ge inf_le_left (fun v =>
    w (show p x = 0 from (v g).2))
  have := Submodule.finrank_lt_finrank_of_lt t
  omega

theorem joint_projection (U : ι → Submodule ℝ (Vec m)) (h : ∀ i, finrank ℝ (U i) ≤ r) :
    ∃ P : Vec m →ₗ[ℝ] Vec r, ∀ i, ∀ x ∈ U i, P x = 0 → x = 0 := by
  induction r generalizing U with
  | zero =>
    refine ⟨0,fun i x v _ => ?_⟩
    rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (h i)),Submodule.mem_bot] at v
  | succ r ih =>
    obtain ⟨p,hp⟩ := common_row U
    obtain ⟨Q,g⟩ := ih (fun i => U i ⊓ LinearMap.ker p)
      (fun i => lower_dimension (U i) p (h i) (hp i))
    let rows : Fin (r+1) → Vec m →ₗ[ℝ] ℝ :=
      Fin.cases p (fun j => (LinearMap.proj j).comp Q)
    let P : Vec m →ₗ[ℝ] Vec (r+1) := LinearMap.pi rows
    refine ⟨P,fun i x v e => g i x ⟨v,?_⟩ ?_⟩
    · exact congrFun e 0
    exact funext fun j => congrFun e j.succ

/-- Linear factorization through the observable pair, extended to all
side values and all decoded vectors. -/
lemma factor_linear {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G] (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ H : F →ₗ[ℝ] G, ∀ x, H (f x) = g x := by
  obtain ⟨a,u⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨H,v⟩ := (g.comp a).exists_extend
  refine ⟨H,fun x => ?_⟩
  let y := f.rangeRestrict x
  have e : f (a y) = f x := congrArg Subtype.val (LinearMap.congr_fun u y)
  have w := h (a y - x) (by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at w
  exact (LinearMap.congr_fun v y).trans w

/-- Coordinates on the image of a maximizing piece and a linear lift to
the side kernel. -/
lemma lift_basis (T : Submodule ℝ (Vec d)) (V : Vec d →ₗ[ℝ] Vec m)
    (h : finrank ℝ (T.map V) = r) :
    ∃ (J : Vec r →ₗ[ℝ] Vec d) (H : Vec m →ₗ[ℝ] Vec r),
      (∀ y, J y ∈ T) ∧ ∀ y, H (V (J y)) = y := by
  let f := V.domRestrict T
  have e : finrank ℝ (LinearMap.range f) = finrank ℝ (Vec r) := by
    rw [show LinearMap.range f = T.map V from V.range_domRestrict T,h]
    simp [Vec]
  let q : LinearMap.range f ≃ₗ[ℝ] Vec r := LinearEquiv.ofFinrankEq _ _ e
  obtain ⟨j,v⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨H,b⟩ := q.toLinearMap.exists_extend
  refine ⟨T.subtype.comp (j.comp q.symm.toLinearMap),H,fun y => (j (q.symm y)).property,?_⟩
  intro y
  have w : f.rangeRestrict (j (q.symm y)) = q.symm y := LinearMap.congr_fun v _
  exact (LinearMap.congr_fun b (f.rangeRestrict (j (q.symm y)))).trans
    ((congrArg q w).trans (q.apply_symm_apply y))

end
end Channel.Query

