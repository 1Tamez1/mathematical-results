import Channel.StarSides

/-! The antipodal diagonal and a transverse edge cannot meet the same
quarter-radius box away from the midpoint of the diagonal. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {M : ℕ} {S : Finset (Vertex 3)} {ε t : ℝ} {f : Vec 3 → ℝ} {g : Fin M → Vec 3}

open Presentation.Mesh

variable {x a b : Vertex 3} {s u : ℝ} {c : Vec 3}

def halfway : Vec 3 := fun _ => 1/2

lemma Crossed.middle (h : Crossed x a b) (e : ε ≤ 1/4)
    (p : Within ε (slide x (flip x) s) c) (q : Within ε (slide a b u) c) :
    slide x (flip x) s = halfway := by
  obtain ⟨i,j,v,r,m,n⟩ := h
  have w : 1/2 ≤ s := by
    obtain ⟨y,z⟩ := p i
    obtain ⟨t,d⟩ := q i
    cases f : x i <;> cases g : a i <;> simp [f,g] at v <;>
      simp [slide,corner,flip,← r,f,g] at y z t d <;> linarith
  have z : s ≤ 1/2 := by
    obtain ⟨y,z⟩ := p j
    obtain ⟨t,d⟩ := q j
    cases f : x j <;> simp [slide,corner,flip,← n,← m,f] at y z t d <;> linarith
  rw [le_antisymm z w]
  funext i
  cases v : x i <;> norm_num [slide,flip,corner,halfway,v]

def rods (S : Finset (Vertex 3)) (g : Fin M → Vec 3) (ε : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ Sᶜ, ∃ s j, Within ε (slide x y s) (g j)

def shown (g : Fin M → Vec 3) := univ.image (round ∘ g)

lemma shown_size (g : Fin M → Vec 3) : (shown g).card ≤ M :=
  card_image_le.trans (by simp)

lemma shown_mem (j : Fin M) : round (g j) ∈ shown g := mem_image.mpr ⟨_,mem_univ _,rfl⟩

lemma rods.fence (z : rods S g ε) (e : ε ≤ 1/4) : Fences S Sᶜ (shown g) := by
  intro x p y q h
  obtain ⟨s,j,v⟩ := z x p y q
  rcases round_edge (by linarith : ε < 1/2) h v with w|w
  · exact Or.inl (mem_image.mpr ⟨j,mem_univ _,w⟩)
  exact Or.inr (mem_image.mpr ⟨j,mem_univ _,w⟩)

lemma rods.unique (z : rods S g ε) (e : ε ≤ 1/4) (p : S.card = 4) (l : M ≤ 3) :
    (shown g).card = 3 ∧ Function.Injective (round ∘ g) := by
  have k := ((z.fence e).three p ((shown_size g).trans l)).1
  refine ⟨k,?_⟩
  have f : (univ.image (round ∘ g)).card = (univ : Finset (Fin M)).card :=
    le_antisymm card_image_le (by rw [card_univ,Fintype.card_fin]; exact l.trans k.ge)
  intro x y w
  exact injOn_of_card_image_eq f (mem_univ x) (mem_univ y) w

end
end Channel.Harper
