import Channel.PlanarCode

/-! Each code with just one message misses a positive fraction of a
fixed finite law. Translating all sites together gives the volume bound. -/
namespace Channel.Planar
open Presentation.Mesh MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {n r : ℕ} {L ε δ p : ℝ} {C : RealCode r 2 1 L}

lemma length (n : ℕ) : (Fintype.card (Nodes n):ℝ) = 9*(3*(n:ℝ)+1) := by
  simp [Nodes]
  ring

lemma node_cube (r n : ℕ) (t : 0 < ε) (e : ε ≤ 1/12) (i : Nodes n) :
    Cube (points r n ε i) := by
  have z : (0 : Vec r) ∈ little 1 r := little_mem.mpr (fun _ => ⟨le_rfl,by simp⟩)
  simpa only [points,zero_add] using legal_site n i.2.2.val i.1 i.2.1 t e z

theorem finite (v : 3 ≤ r) (l : 0 < L) (t : 0 < ε) (e : ε ≤ 1/12) (d : 0 < δ)
    (b : Worst r 2 L ε δ p 1) :
    1 ≤ 9*(3*(mesh L ε δ:ℝ)+1)*p := by
  let n := mesh L ε δ
  let W := Fintype.equivFin (Nodes n)
  let f := points r n ε ∘ W.symm
  have q : 0 < Fintype.card (Nodes n) := Fintype.card_pos
  have a : ∀ i, Cube (f i) := fun i => node_cube _ _ t e _
  obtain ⟨C,_,E,h,u,g⟩ := b _ (Digital.finite_prior q a)
  rw [← Query.prob_event (show Measurable f from Measurable.of_discrete) h,
    coins_real,div_le_iff₀ (by exact_mod_cast q : (0:ℝ) < Fintype.card (Nodes n))] at u
  have z : (0 : Vec r) ∈ little 1 r := little_mem.mpr (fun _ => ⟨le_rfl,by simp⟩)
  obtain ⟨i,w⟩ := obstruction C v l t e d z
  have y : f (W i) ∈ E := by
    by_contra x
    apply w
    simpa [f,W,n] using g _ (a _) x
  have c := card_pos.mpr (show (univ.filter fun i => f i ∈ E).Nonempty from
    ⟨W i,mem_filter.mpr ⟨mem_univ _,y⟩⟩)
  rw [length,mul_comm p] at u
  exact le_trans (by exact_mod_cast (show 1 ≤ _ from c)) u

theorem volume (v : 3 ≤ r) (l : 0 < L) (t : 0 < ε) (e : ε ≤ 1/12) (d : 0 < δ)
    (b : Pass C (uniform r) ε δ p) :
    (1/2:ℝ)^r ≤ 9*(3*(mesh L ε δ:ℝ)+1)*p := by
  obtain ⟨_,E,h,u,g⟩ := b
  let n := mesh L ε δ
  let μ : Measure (Vec r) := MeasureTheory.volume.restrict (little 1 r)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [little_volume]; finiteness)
  let S (i : Nodes n) := (fun x => x+points r n ε i) ⁻¹' E
  have c : little 1 r ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i,w⟩ := obstruction C v l t e d hx
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    by_contra y
    exact w (g _ (legal_site n i.2.2.val i.1 i.2.1 t e hx) y)
  have m (i) : μ.real (S i) ≤ p := by
    have e' : S i ∩ little 1 r ⊆ (fun x => x+points r n ε i) ⁻¹' (E ∩ little 0 r) :=
      fun x a => ⟨a.1,in_region n i.2.2.val i.1 i.2.1 t e a.2⟩
    have f : MeasureTheory.volume ((fun x => x+points r n ε i) ⁻¹' (E ∩ little 0 r)) ≠ ⊤ := by
      rw [measure_preimage_add_right]
      exact ne_top_of_le_ne_top (by rw [little_volume]; finiteness)
        (measure_mono Set.inter_subset_right)
    rw [uniform,measureReal_restrict_apply h] at u
    unfold μ
    rw [measureReal_restrict_apply (show MeasurableSet (S i) from
      (measurable_id.add_const _) h)]
    refine (measureReal_mono e' f).trans ?_
    rw [Measure.real,measure_preimage_add_right]
    exact u
  have a : μ.real (little 1 r) = (1/2:ℝ)^r := by
    unfold μ
    rw [measureReal_restrict_apply (little_borel _ _),Set.inter_self,Measure.real,little_volume,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [← a]
  refine ((measureReal_mono c).trans (measureReal_iUnion_fintype_le S)).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,length,n] using
    sum_le_sum (s:=univ) (fun i _ => m i)

lemma mesh_cost (l : 0 < L) (t : 0 < ε) (d : 0 < δ) (u : δ ≤ L*ε) :
    9*(3*(mesh L ε δ:ℝ)+1)*δ ≤ 198*(L*ε) := by
  have v : (mesh L ε δ:ℝ) < 6*L*ε/δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have g : (mesh L ε δ:ℝ)-1 < 6*L*ε/δ := by linarith
  linarith [(lt_div_iff₀ d).mp g]

theorem required (v : 3 ≤ r) (l : 0 < L) (t : 0 < ε) (e : ε ≤ 1/12) (d : 0 < δ)
    (q : 0 ≤ p) (u : δ ≤ L*ε) (b : Worst r 2 L ε δ p 1) :
    δ ≤ 198*(L*ε)*p := by
  have w := mul_le_mul_of_nonneg_right (finite v l t e d b) d.le
  linarith [mul_le_mul_of_nonneg_right (mesh_cost l t d u) q]

end
end Channel.Planar
