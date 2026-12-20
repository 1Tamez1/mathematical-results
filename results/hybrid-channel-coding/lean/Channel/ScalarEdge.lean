import Channel.CubeMedian
import Channel.Dense

/-! A single fiber of every continuous scalar meets enough edges
to force the full middle binomial count of boxes. This uses no
regularity of the rule choosing the covering box. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)} {M : ℕ} {ε L δ : ℝ}

open Presentation.Mesh MeasureTheory

def corner (x : Vertex n) : Vec n := fun i => if x i then 1 else 0

def round (x : Vec n) : Vertex n := fun i => decide (1/2 < x i)

def slide (x y : Vertex n) (s : ℝ) : Vec n :=
  fun i => (1-s) * corner x i + s * corner y i

@[simp] lemma slide_start (x y : Vertex n) : slide x y 0 = corner x := by
  ext i
  simp [slide]

@[simp] lemma slide_end (x y : Vertex n) : slide x y 1 = corner y := by
  ext i
  simp [slide]

lemma slide_inside (x y : Vertex n) :
    Set.MapsTo (slide x y) (Set.Icc (0:ℝ) 1) (unitBox n) := by
  intro t h i
  have a := h.1
  have b := h.2
  simp only [slide,corner]
  split_ifs <;> constructor <;> linarith

lemma round_edge {s : ℝ} {a : Vec n} (e : ε < 1/2)
    (g : Edge x y) (h : Within ε (slide x y s) a) :
    round a = x ∨ round a = y := by
  apply g.ends
  intro i
  by_cases q : x i = y i
  · have u : slide x y s i = corner x i := by
      simp only [slide,corner,q]
      ring
    obtain ⟨b,t⟩ := h i
    rw [u] at b t
    left
    cases v : x i
    · have w : ¬(1:ℝ)/2 < a i := by simp [corner,v] at t; linarith
      exact decide_eq_false w
    have w : (1:ℝ)/2 < a i := by simp [corner,v] at b; linarith
    exact decide_eq_true w
  cases p : x i <;> cases r : y i <;> cases j : round a i <;> simp_all

theorem fiber (p : 0 < n) {f : Vec n → ℝ} (h : ContinuousOn f (unitBox n)) :
    ∃ t, ∀ (M : ℕ) (g : Fin M → Vec n), ∀ ε : ℝ, ε < 1/2 →
    (∀ x, Cube x → f x = t → ∃ j, Within ε x (g j)) → center n ≤ M := by
  obtain ⟨t,v⟩ := median p (f ∘ corner)
  refine ⟨t,fun M g ε e q => le_trans (v (univ.image (round ∘ g)) ?_)
    (card_image_le.trans (by simp))⟩
  intro x y w a b
  have u : Continuous (slide x y) := by unfold slide; fun_prop
  have j : t ∈ Set.Icc ((f ∘ slide x y) 0) ((f ∘ slide x y) 1) := by
    simpa only [Function.comp_apply,slide_start,slide_end,Set.mem_Icc] using And.intro a b
  obtain ⟨s,m,k⟩ := intermediate_value_Icc zero_le_one
    (h.comp u.continuousOn (slide_inside x y)) j
  obtain ⟨i,r⟩ := q _ (slide_inside x y m) k
  rcases round_edge e w r with r|r
  · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,r⟩)
  exact Or.inr (mem_image.mpr ⟨i,mem_univ _,r⟩)

theorem all_lower (p : 0 < n) (l : 0 ≤ L) (d : 0 ≤ δ) (e : ε < 1/2)
    (c : AllPoints n 1 L ε δ M) : center n ≤ M := by
  obtain ⟨C,_,h⟩ := c
  let f (x : Vec n) := C.analog x 0
  have u : ContinuousOn f (unitBox n) :=
    (continuous_apply _).comp_continuousOn (analog_lipschitz C l).continuousOn
  obtain ⟨t,g⟩ := fiber p u
  refine g M (fun j => C.decode j (fun _ => t)) ε e (fun x v r => ⟨C.digital x,?_⟩)
  have w : (fun _ : Fin 1 => t) = C.analog x := by
    funext j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact r.symm
  rw [w]
  exact h _ v _ (Within.self _ d)

end
end Channel.Harper
