import Channel.QuarterGap

/-! Moving a reading by the noise radius preserves the tag of each
clean crossing. An edge cover on one side of a balanced cut cannot
move entirely to the other side in a single such step. -/
namespace Channel.GuardCut
open Finset Presentation.Mesh MeasureTheory Channel.Harper
open scoped Classical
noncomputable section

variable {M : ℕ} {S : Finset (Vertex 3)} {ε δ L t u : ℝ} {C : RealCode 3 1 M L}

lemma two_spokes (x : Vertex 3) :
    ∃ z ∈ star x, ∃ a ∈ (star x)ᶜ, ∃ b ∈ (star x)ᶜ, a ≠ b ∧ Edge z a ∧ Edge z b := by
  let z := turn x 0
  have v {i : Fin 3} (p : i ≠ 0) : turn z i ∈ (star x)ᶜ := by
    refine mem_compl.mpr (fun f => star_edge f ⟨0,i,p.symm,?_,?_⟩)
    · simp [Harper.flip,turn_else _ p.symm,z]
    simp [Harper.flip,turn_else _ p,z]
  refine ⟨z,mem_insert_of_mem (mem_image.mpr ⟨0,mem_univ _,rfl⟩),_,
    v (i:=1) (by decide),_,v (i:=2) (by decide),?_,
    Edge.comm (not_two_turn _ _),Edge.comm (not_two_turn _ _)⟩
  intro e
  have g := congrFun e 1
  rw [turn_here,turn_else _ (by decide : (1:Fin 3) ≠ 2)] at g
  simp at g

def Common (S : Finset (Vertex 3)) (g h : Fin M → Vec 3) (ε : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ Sᶜ, ∃ s j, Within ε (Harper.slide x y s) (g j) ∧ Within ε (Harper.slide x y s) (h j)

lemma Common.fence {g h : Fin M → Vec 3} (p : Common S g h ε) (e : ε < 1/2) :
    Fences S Sᶜ (shown g) := by
  intro x i y j k
  obtain ⟨s,a,b,_⟩ := p _ i _ j
  rcases round_edge e k b with w|w
  · exact Or.inl (mem_image.mpr ⟨a,mem_univ _,w⟩)
  exact Or.inr (mem_image.mpr ⟨a,mem_univ _,w⟩)

lemma Common.symm {g h : Fin M → Vec 3} (p : Common S g h ε) : Common S h g ε := by
  intro x a y b
  obtain ⟨s,j,r,f⟩ := p x a y b
  exact ⟨s,j,f,r⟩

theorem Common.persist {g h : Fin M → Vec 3} (p : Common S g h ε) (e : ε < 1/2)
    (a : S.card = 4) (m : M ≤ 3) (w : shown g ⊆ S) : shown h ⊆ S := by
  rcases ((p.symm.fence e).three a ((shown_size h).trans m)).2 with j|j
  · exact j
  obtain ⟨x,_,_,b⟩ := (p.fence e).star a ((shown_size g).trans m) w
  have k := ((p.fence e).three a ((shown_size g).trans m)).1
  have f : (univ.image (Harper.round ∘ g)).card = (univ : Finset (Fin M)).card :=
    le_antisymm card_image_le (by rw [card_univ,Fintype.card_fin]; exact m.trans k.ge)
  have r : Function.Injective (Harper.round ∘ g) := fun i i' v =>
    injOn_of_card_image_eq f (mem_univ i) (mem_univ i') v
  obtain ⟨z,u,y,v,y',v',t,l,o⟩ := two_spokes x
  rw [← b] at u v v'
  have find (c : Vertex 3) (s : c ∈ Sᶜ) (l : Edge z c) :
      ∃ i, (Harper.round ∘ g) i = z ∧ Harper.round (h i) = c := by
    obtain ⟨d,i,q,q'⟩ := p z u c s
    exact ⟨i,(round_edge e l q).resolve_right (fun k =>
      mem_compl.mp s (w (mem_image.mpr ⟨i,mem_univ _,k⟩))),
      (round_edge e l q').resolve_left (fun k =>
        mem_compl.mp (j (mem_image.mpr ⟨i,mem_univ _,k⟩)) u)⟩
  obtain ⟨i,g₁,h₁⟩ := find _ v l
  obtain ⟨i',g₂,h₂⟩ := find _ v' o
  have d := r (g₁.trans g₂.symm)
  subst i'
  exact (t (h₁.symm.trans h₂)).elim

end
end Channel.GuardCut
