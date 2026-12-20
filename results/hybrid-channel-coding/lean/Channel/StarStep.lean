import Channel.StarSwitch

/-! A finite chain of nearby readings suffices. Neither the message
nor the decoder has to be continuous. -/
namespace Channel.GuardCut
open Finset Presentation.Mesh MeasureTheory Channel.Harper
open scoped Classical
noncomputable section

variable {M : ℕ} {S : Finset (Vertex 3)} {ε δ L t u : ℝ} {C : RealCode 3 1 M L}

def value (C : RealCode 3 1 M L) (x : Vec 3) := C.analog x 0

def screens (C : RealCode 3 1 M L) (t : ℝ) : Fin M → Vec 3 :=
  fun i => C.decode i (fun _ => t)

lemma robust (a : Entire C ε δ) {x : Vec 3} (v : Cube x)
    (j : value C x ≤ t) (k : t ≤ value C x + δ) :
    Within ε x (screens C t (C.digital x)) := by
  apply a _ v
  intro i
  rw [Subsingleton.elim i (0:Fin 1)]
  change value C x ≤ t+δ ∧ t ≤ value C x+δ
  exact ⟨by linarith,k⟩

lemma passed (a : Entire C ε δ) (d : 0 ≤ δ) : Covered (value C) t (screens C t) ε := by
  intro x v q
  exact ⟨C.digital x,robust a v q.le (by rw [q]; exact le_add_of_nonneg_right d)⟩

lemma step (a : Entire C ε δ) (d : 0 ≤ δ) (l : 0 ≤ L)
    (v : Across S (value C) t) (p : t ≤ u) (q : u ≤ t+δ) :
    Common S (screens C t) (screens C u) ε := by
  have g : ContinuousOn (value C) (unitBox 3) :=
    (continuous_apply _).comp_continuousOn (analog_lipschitz C l).continuousOn
  intro x b y c
  have h : Continuous (Harper.slide x y) := by unfold Harper.slide; fun_prop
  have f := g.comp h.continuousOn (slide_inside x y)
  have e : ∃ s ∈ Set.Icc (0:ℝ) 1, (value C ∘ Harper.slide x y) s = t := by
    rcases v _ b _ c with w|w
    · exact intermediate_value_Icc zero_le_one f (by simpa using w)
    exact intermediate_value_Icc' zero_le_one f (by simpa using w)
  obtain ⟨s,w,z⟩ := e
  change value C (Harper.slide x y s) = t at z
  have r := slide_inside x y w
  exact ⟨s,C.digital (Harper.slide x y s),robust a r z.le (by rw [z]; linarith),
    robust a r (z.le.trans p) (by rw [z]; exact q)⟩

lemma walk {a b d : ℝ} (q : a ≤ b) (p : 0 < d) {P : ℝ → Prop}
    (h : P a) (step : ∀ t, a ≤ t → t ≤ b → P t → ∀ u, t ≤ u → u ≤ t+d → P u) :
    P b := by
  obtain ⟨m,e⟩ := exists_nat_gt ((b-a)/d)
  have f (i : ℕ) : P (min (a+i*d) b) := by
    induction i with
    | zero => simpa [min_eq_left q] using h
    | succ i ih =>
      have t : 0 ≤ (i:ℝ)*d := by positivity
      have v : a ≤ min (a+i*d) b := le_min (by linarith) q
      refine step _ v (min_le_right _ _) ih _ ?_ ?_
      · exact min_le_min (by push_cast; linarith) le_rfl
      rw [← min_add_add_right]
      exact min_le_min (by push_cast; linarith) (by linarith)
  have g := (div_lt_iff₀ p).mp e
  simpa only [min_eq_right (by linarith : b ≤ a+m*d)] using f m

end
end Channel.GuardCut
