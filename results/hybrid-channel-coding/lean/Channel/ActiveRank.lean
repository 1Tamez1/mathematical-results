import Channel.Review

/-! The effective dimension of the vector of clipped scores is exactly
the maximum simultaneous strict rank on the side-preserving directions. -/
namespace Channel.Query.Table
open Presentation.Mesh MeasureTheory Set Module
open scoped Classical
noncomputable section

variable {d s m : ℕ} (T : Table d s m) {x z : Vec d}
  {I J : Finset (Fin m)} {i : Fin m} {t : ℝ}

def rank (I : Finset (Fin m)) := finrank ℝ ((hidden T.task).map (T.slope I))

lemma monotone_rank (g : I ⊆ J) : T.rank I ≤ T.rank J := by
  have v : T.slope I = (mask I).comp (T.slope J) := by
    ext x i
    by_cases q : i ∈ I
    · simp [slope,mask,q,g q]
    simp [slope,mask,q]
  unfold rank
  rw [v,Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

lemma quotient_rank (q : ∀ z ∈ hidden T.task, T.slope I z = T.slope J z) :
    T.rank I = T.rank J := by
  have e : (hidden T.task).map (T.slope I) = (hidden T.task).map (T.slope J) := by
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨z,h,(q z h).symm⟩
    rintro ⟨z,h,rfl⟩
    exact ⟨z,h,q z h⟩
  rw [rank,rank,e]

lemma plateau (b : patch T.task x t ⊆ T.region I) (p : 0 < t)
    (u : i ∈ I) (v : T.prob x i = T.floor) (h : z ∈ tangent T.task) :
    T.prob z i = 0 := by
  let a := t / (1 + ‖z‖)
  have w : 0 < a := by unfold a; positivity
  have r : ‖a • z‖ ≤ t := by
    rw [norm_smul,Real.norm_of_nonneg w.le]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) w.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have g : a • z ∈ tangent T.task := Submodule.smul_mem _ _ h
  have e := T.region_in (i:=i) (b (show x + a • z ∈ patch T.task x t from
    ⟨_,g,r,rfl⟩))
  have f := T.region_in (i:=i) (b (show x + -(a • z) ∈ patch T.task x t from
    ⟨_,(tangent T.task).neg_mem g,by rw [norm_neg]; exact r,rfl⟩))
  simp only [u,if_true,map_add,map_neg,map_smul,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,
    smul_eq_mul,v] at e f
  exact (mul_eq_zero.mp (show a*T.prob z i = 0 by linarith)).resolve_left w.ne'

lemma center_rank (b : patch T.task x t ⊆ T.region I) (p : 0 < t) :
    T.rank I = T.rank (T.active x) := by
  have hx := b (patch_center T.task x p.le)
  apply T.quotient_rank
  intro z hz
  ext i
  by_cases q : i ∈ T.active x
  · simp [slope,mask,q,T.active_subset hx q]
  by_cases w : i ∈ I
  · have g := T.region_in (i:=i) hx
    rw [if_pos w] at g
    have e := le_antisymm (not_lt.mp (mt T.mem_active.mpr q)) g
    simp [slope,mask,q,w,T.plateau b p w e hz.1]
  simp [slope,mask,q,w]

theorem active_rank :
    IsGreatest {n | ∃ x ∈ T.domain, T.rank (T.active x) = n} T.subdivision.rank := by
  constructor
  · obtain ⟨I,e⟩ := T.subdivision.max_piece
    obtain ⟨x,t,p,b⟩ := I.property
    exact ⟨x,(b (patch_center _ _ p.le)).1,(T.center_rank b p).symm.trans e⟩
  rintro _ ⟨x,v,rfl⟩
  obtain ⟨I,t⟩ := T.cover _ v
  exact (T.monotone_rank (T.active_subset t)).trans (T.subdivision.dims I)

theorem simultaneous_rank :
    IsGreatest {n | ∃ I, (∃ x ∈ T.domain, ∀ i ∈ I, T.floor < T.prob x i) ∧ T.rank I = n}
      T.subdivision.rank := by
  obtain ⟨⟨x,hx,e⟩,g⟩ := T.active_rank
  refine ⟨⟨T.active x,⟨x,hx,fun _ hi => T.mem_active.mp hi⟩,e⟩,?_⟩
  rintro _ ⟨I,⟨y,hy,b⟩,rfl⟩
  exact (T.monotone_rank (J:=T.active y) (fun i hi => T.mem_active.mpr (b i hi))).trans
    (g ⟨y,hy,rfl⟩)

end
end Channel.Query.Table
