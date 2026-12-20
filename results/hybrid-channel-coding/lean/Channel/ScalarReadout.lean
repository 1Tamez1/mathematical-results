import Channel.ScalarProfile

/-! Make a Borel choice of hitting tables, including on all ties.
Rounding a spanning rectangle stays inside every coordinate interval
that already contains both endpoint reconstructions. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

lemma cross_borel (exactly : Bool) (F : Node r n → ℝ) (a b : Node r n) :
    MeasurableSet {s | Cross exactly F s a b} := by
  let S := Set.Icc (F a) (F b)
  by_cases h : exactly = true ∨ a = b
  · have t : {s | Cross exactly F s a b} = S := by
      ext s
      simp only [Cross,Set.mem_setOf,Set.mem_Icc,S]
      tauto
    rw [t]
    exact measurableSet_Icc
  have t : {s | Cross exactly F s a b} = S ∩ (Set.range F)ᶜ := by
    ext s
    simp only [Cross,Set.mem_setOf,Set.mem_inter_iff,Set.mem_compl_iff,S,Set.mem_Icc]
    tauto
  rw [t]
  exact measurableSet_Icc.inter (Set.finite_range F).measurableSet.compl

lemma hits_borel (exactly : Bool) (F : Node r n → ℝ) (D : Fin M → Node r n) :
    MeasurableSet {s | Hits exactly F s D} := by
  have e : {s | Hits exactly F s D} =
      ⋂ a, ⋂ b, {s | Cross exactly F s a b → ∃ j, Between a b (D j)} := by
    ext s
    simp only [Hits,Set.mem_setOf,Set.mem_iInter]
  rw [e]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  by_cases c : ∃ j, Between a b (D j)
  · simp [c]
  simpa only [c,imp_false] using (cross_borel exactly F a b).compl

lemma Display.decoder (h : Display exactly F M) :
    ∃ G : Fin M → ℝ → Vec r, (∀ i, Measurable (G i)) ∧
      ∀ s a b, Cross exactly F s a b →
        ∃ j, ∃ w, Between a b w ∧ G j s = Digital.center w := by
  let T := Fin M → Node r n
  let U (D : T) := {s | Hits exactly F s D}
  obtain ⟨index,b,w⟩ := Query.label_exists U (hits_borel exactly F)
  let pick s := (Fintype.equivFin T).symm (index s)
  refine ⟨fun i s => Digital.center (pick s i),fun i => ?_,fun s a j v => ?_⟩
  · exact (show Measurable (fun t => Digital.center ((Fintype.equivFin T).symm t i))
      from Measurable.of_discrete).comp b
  have c : Hits exactly F s (pick s) := w s (h s)
  obtain ⟨i,u⟩ := c a j v
  exact ⟨i,_,u,rfl⟩

lemma center_mono {a b : Node r n} {i : Fin r} (h : a i ≤ b i) :
    Digital.center a i ≤ Digital.center b i := by
  unfold Digital.center
  exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast h) le_rfl) (by positivity)

lemma Between.within {a b c : Node r n} (g : Between a b c) {x : Vec r}
    (u : Within ε x (Digital.center a)) (v : Within ε x (Digital.center b)) :
    Within ε x (Digital.center c) := by
  intro i
  rcases g i with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨(u i).1.trans (add_le_add (center_mono p) le_rfl),(center_mono q).trans (v i).2⟩
  exact ⟨(v i).1.trans (add_le_add (center_mono p) le_rfl),(center_mono q).trans (u i).2⟩

end
end Channel.ScalarPlan
