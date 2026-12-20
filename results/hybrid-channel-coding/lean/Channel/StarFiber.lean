import Channel.StarBoxes

/-! For a bisection and three small boxes, every reading between
the middle two corner values is forced to be the midpoint reading. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {M : ℕ} {S : Finset (Vertex 3)} {ε t : ℝ} {f : Vec 3 → ℝ} {g : Fin M → Vec 3}

open Presentation.Mesh MeasureTheory

def Across (S : Finset (Vertex 3)) (f : Vec 3 → ℝ) (t : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ Sᶜ, (f (corner x) ≤ t ∧ t ≤ f (corner y)) ∨
    (f (corner y) ≤ t ∧ t ≤ f (corner x))

def Covered (f : Vec 3 → ℝ) (t : ℝ) (g : Fin M → Vec 3) (ε : ℝ) :=
  ∀ x, Cube x → f x = t → ∃ j, Within ε x (g j)

lemma Across.flipSides (h : Across S f t) : Across Sᶜ f t := by
  intro x a y b
  rw [compl_compl] at b
  exact (h _ b _ a).symm

lemma Across.pass (h : Across S f t) (v : ContinuousOn f (unitBox 3))
    (p : Covered f t g ε) (x : Vertex 3) (a : x ∈ S) (y : Vertex 3) (b : y ∈ Sᶜ) :
    ∃ s j, f (slide x y s) = t ∧ Within ε (slide x y s) (g j) := by
  have u : Continuous (slide x y) := by unfold slide; fun_prop
  have c := v.comp u.continuousOn (slide_inside x y)
  have e : ∃ s ∈ Set.Icc (0:ℝ) 1, (f ∘ slide x y) s = t := by
    rcases h _ a _ b with w|w
    · exact intermediate_value_Icc zero_le_one c (by simpa using w)
    exact intermediate_value_Icc' zero_le_one c (by simpa using w)
  obtain ⟨s,u,r⟩ := e
  obtain ⟨j,d⟩ := p _ (slide_inside _ _ u) r
  exact ⟨s,j,r,d⟩

lemma Across.rods (h : Across S f t) (v : ContinuousOn f (unitBox 3)) (p : Covered f t g ε) :
    Harper.rods S g ε := by
  intro x a y b
  obtain ⟨s,j,_,d⟩ := h.pass v p x a y b
  exact ⟨s,j,d⟩

lemma Across.midpoint (h : Across S f t) (v : ContinuousOn f (unitBox 3)) (p : Covered f t g ε)
    (e : ε ≤ 1/4) (q : S.card = 4) (l : M ≤ 3) (b : shown g ⊆ S) :
    f halfway = t := by
  have r := h.rods v p
  have j := (r.unique e q l).2
  obtain ⟨x,a,d,w⟩ := (r.fence e).star q ((shown_size g).trans l) b
  obtain ⟨s,i,t',m⟩ := h.pass v p x a (flip x) (mem_compl.mpr (by rw [w]; exact antipode x))
  have g' := shown_mem (g:=g) i
  have n : round (g i) ∈ star x := w ▸ b g'
  obtain ⟨y,z,o,k⟩ := spoke n (fun u => d (u ▸ g'))
  obtain ⟨u,i',p'⟩ := r _ (b g') y (mem_compl.mpr (by rw [w]; exact z))
  have h' : round (g i') = round (g i) :=
    (round_edge (by linarith : ε < 1/2) o p').resolve_right (fun v =>
      z (w ▸ b (v ▸ shown_mem (g:=g) i')))
  have i_eq : i' = i := j h'
  subst i'
  rw [k.middle e m p'] at t'
  exact t'

lemma Across.forced (h : Across S f t) (v : ContinuousOn f (unitBox 3)) (p : Covered f t g ε)
    (e : ε ≤ 1/4) (q : S.card = 4) (l : M ≤ 3) : f halfway = t := by
  rcases (((h.rods v p).fence e).three q ((shown_size g).trans l)).2 with b|b
  · exact h.midpoint v p e q l b
  exact h.flipSides.midpoint v p e (by rw [card_compl,full,q]; decide) l b

end
end Channel.Harper
