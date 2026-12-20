import Channel.Entropy
import Channel.QueryFrame
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Noiseless finite testing fails already for one scalar. In fact one
linear measurement, suitably scaled, is injective on any prescribed
countable set. An arbitrary countable law can be recovered exactly. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r m M : ℕ} {L ε : ℝ} {μ : Measure (Vec r)} {S : Set (Vec r)}

def pairing (v : Vec r) : Vec r →ₗ[ℝ] ℝ where
  toFun x := ∑ i, v i * x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum,mul_left_comm]

lemma pair_symm (v x : Vec r) : pairing v x = pairing x v := by
  simp [pairing,mul_comm]

lemma scalar_avoid (v : Vec r) (z : v ≠ 0) : ∀ᵐ w ∂volume, pairing w v ≠ 0 := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp z
  have b : LinearMap.ker (pairing v) ≠ ⊤ := by
    intro e
    let x : Vec r := fun i => if j = i then 1 else 0
    have g : pairing v x = 0 := LinearMap.mem_ker.mp (e.symm ▸ Submodule.mem_top)
    apply h
    simpa [pairing,x] using g
  rw [ae_iff]
  refine measure_mono_null ?_ (volume.addHaar_submodule _ b)
  intro w e
  exact LinearMap.mem_ker.mpr ((pair_symm v w).trans (not_not.mp e))

lemma scalar_separates (t : S.Countable) :
    ∃ U : Vec r →ₗ[ℝ] Vec 1, Set.InjOn U S := by
  haveI := t.to_subtype
  have a : ∀ᵐ w ∂volume, ∀ x y : S, x ≠ y → pairing w (x.val-y.val) ≠ 0 := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
    by_cases h : x = y
    · exact ae_of_all _ fun _ g => (g h).elim
    exact (scalar_avoid _ (sub_ne_zero.mpr (fun z => h (Subtype.ext z)))).mono fun _ v _ => v
  obtain ⟨w,h⟩ := a.exists
  refine ⟨LinearMap.pi (fun _ : Fin 1 => pairing w),?_⟩
  intro x hx y hy e
  by_contra v
  have g : pairing w x = pairing w y := congrFun e 0
  exact h ⟨x,hx⟩ ⟨y,hy⟩ (fun z => v (congrArg Subtype.val z)) (by rw [map_sub,g,sub_self])

theorem countable_exact (t : S.Countable) (q : S ⊆ unitBox r) (l : 1 ≤ L) :
    ∃ C : RealCode r 1 1 L, Legal C ∧ ∀ x ∈ S, C.Good 0 0 x := by
  haveI := t.to_subtype
  obtain ⟨U,inj⟩ := scalar_separates t
  obtain ⟨K,_,⟨F⟩⟩ := Query.frame_exists (K:=Query.speed U) (box_compact r)
    U.continuous_of_finiteDimensional.continuousOn (fun x _ y _ => Query.speed_le U x y)
  let f (z : S) := F.feature z.val
  have undo (z : S) : U z.val = F.undo (f z) := by
    have g := F.accuracy z.val (q z.property) (f z)
    rw [show F.feature z.val = f z by rfl,dist_self,mul_zero] at g
    exact dist_le_zero.mp g
  have i : Function.Injective f := by
    intro x y e
    exact Subtype.ext (inj x.property y.property (by rw [undo x,undo y,e]))
  let C : RealCode r 1 1 L := {
    analog := F.feature
    bounded := fun v => F.mem _ v
    lip := fun v w b a => (within_dist (mul_nonneg (zero_le_one.trans l) b)).mpr
      ((F.nonexp _ v _ w).trans (((within_dist b).mp a).trans (le_mul_of_one_le_left b l)))
    digital := fun _ => 0
    decode := fun _ => inverseTable f Subtype.val }
  refine ⟨C,⟨measurable_const,(inverseTable_borel f Subtype.val).comp measurable_snd⟩,
    fun x hx z hz => ?_⟩
  rw [← Ray.within_zero hz]
  change Within 0 x (inverseTable f Subtype.val (f ⟨x,hx⟩))
  rw [inverseTable_hit _ i]
  exact Within.self _ le_rfl

theorem countable_pass (_u : Prior μ) (t : S.Countable) (v : ∀ᵐ x ∂μ, x ∈ S) (l : 1 ≤ L) :
    ∃ C : RealCode r 1 1 L, Pass C μ 0 0 0 := by
  obtain ⟨C,b,g⟩ := countable_exact (t.mono (Set.inter_subset_left (t:=unitBox r)))
    Set.inter_subset_right l
  have z : μ Sᶜ = 0 := ae_iff.mp v
  exact ⟨C,b,Sᶜ,t.measurableSet.compl,by simp [Measure.real,z],
    fun x hx a => g x ⟨not_not.mp a,hx⟩⟩

theorem no_countable_test (m A : ℕ) (b : 0 < m) (l : 1 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ μ : Measure (Vec (1+m)), Prior μ → ∀ S : Set (Vec (1+m)), S.Countable →
        (∀ᵐ x ∂μ, x ∈ S) → ∃ C : RealCode (1+m) 1 1 L, Pass C μ 0 0 0) ∧
      ∀ M, UniformBudget (1+m) 1 L ε 0 0 M → A < M := by
  have g : 0 ≤ scalarLoss m := by unfold scalarLoss; positivity
  let T := scalarLoss m * A + 1
  have t : 1 ≤ T := le_add_of_nonneg_left (by positivity)
  have f := zero_lt_one.trans_le t
  refine ⟨1/T,by positivity,(div_le_one f).mpr t,
    fun _ h _ c v => countable_pass h c v l,?_⟩
  rintro M ⟨C,w⟩
  have y := proposition_six w (by positivity) (zero_le_one.trans l)
  rw [one_div,one_div,inv_inv] at y
  have x := (le_self_pow₀ t b.ne').trans y
  by_contra! a
  exact (show scalarLoss m * A < T from lt_add_one _).not_ge
    (x.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) g))

end
end Channel
