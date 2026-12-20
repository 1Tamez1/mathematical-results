import Channel.StarExact

/-! A two-tag cut in three dimensions is impossible at full volume.
This includes the quarter threshold, where only the lower extraction
argument for the finite test is available. -/
namespace Channel.Quarter
open MeasureTheory Presentation.Mesh Finset Channel.ScalarPlan
open scoped Classical
noncomputable section

open Harper

lemma side_bound {S D : Finset (Vertex 3)} (h : Fences S Sᶜ D) (p : 0 < (S \ D).card) :
    (Sᶜ \ D).card ≤ 4 := by
  obtain ⟨x,g⟩ := card_pos.mp p
  have v : Sᶜ \ D ⊆ (star x)ᶜ := by
    intro y a
    obtain ⟨i,j⟩ := mem_sdiff.mp g
    obtain ⟨k,l⟩ := mem_sdiff.mp a
    exact mem_compl.mpr (fun z => (h _ i _ k (star_edge z)).elim j l)
  exact (card_le_card v).trans (by rw [card_compl,full,star_count]; decide)

theorem low {M : ℕ} (p : Plan false 3 1 M) : 3 ≤ M := by
  obtain ⟨F,_,d⟩ := p
  have g := d.tests
  by_contra! h
  obtain ⟨w,a,b⟩ := small_jump (F ∘ key) M 3 (by decide) g.tied
  obtain ⟨D,u,e⟩ := g.fence w
  let S := univ.filter fun x => F (key x) ≤ F (key w)
  change 3 ≤ S.card at a
  change S.card ≤ 3+M at b
  change Fences S Sᶜ D at e
  have y := left_size S D
  have z := left_size Sᶜ D
  rw [card_compl,full] at z
  have b' : Fences Sᶜ Sᶜᶜ D := by rw [compl_compl]; exact e.comm
  have q := side_bound e (by omega)
  have f := side_bound b' (by omega)
  rw [compl_compl] at f
  have u' := three_pair e.separated
  rw [card_image_of_injective _ flip_injective] at u'
  have r := three_pair e.separated.comm
  rw [card_image_of_injective _ flip_injective] at r
  have m := part_size S D
  omega

theorem volume_lower {M : ℕ} {L ε : ℝ} (l : 1 ≤ L) (u : 0 ≤ ε) (v : ε < 1/2)
    (w : UniformBudget 3 1 L ε 0 0 M) : 3 ≤ M :=
  low (volume_plan u (zero_le_one.trans l) (by norm_num; linarith) w)

end
end Channel.Quarter
