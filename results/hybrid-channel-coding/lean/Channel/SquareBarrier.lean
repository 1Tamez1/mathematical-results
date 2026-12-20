import Channel.SquareGeometry

/-! Any regular level defines a barrier. Each message contributes at
most one rounded site, shared across every chord crossing this level.
At an atom of the vertex values the tie itself costs that many tags. -/
namespace Channel.Square
open Finset MeasureTheory Presentation.Mesh Channel.Scalar
open scoped Classical
noncomputable section

variable {q r n M : ℕ} {u : Vec r} {ε L : ℝ} {a : Fin q → ℝ} {i j : Fin q}
    {x : Vec r} {t : ℝ} {E : Set (Vec r)}
    {C : RealCode r 1 M L}

def answer (C : RealCode r 1 M L) (t : ℝ) (i : Fin M) := C.decode i (fun _ => t)

lemma center (g : C.Good ε 0 x) (h : value C x = t) :
    Within ε x (answer C t (C.digital x)) := by
  have a : (fun _ : Fin 1 => t) = C.analog x := by
    funext j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact h.symm
  rw [answer,a]
  exact g _ (Within.self _ le_rfl)

variable (G : ArrayGrid r n q u ε)

def readings (C : RealCode r 1 M L) (p : Site q) := value C (vertex u (G.site p))

lemma ties_bound (e : 0 ≤ ε) (p : 0 < q)
    (h : ∀ a, C.Good ε 0 (vertex u (G.site a))) (t : ℝ) :
    (univ.filter fun a => readings G C a = t).card ≤ M := by
  choose z hz using fun i => G.nearest p (answer C t i)
  have f : (univ.filter fun a => readings G C a = t) ⊆ image z univ := by
    intro a w
    have d := center (h a) (show value C (vertex u (G.site a)) = t from (mem_filter.mp w).2)
    exact mem_image.mpr ⟨_,mem_univ _,ArrayGrid.vertex_eq e (hz _) d⟩
  exact ((card_le_card f).trans card_image_le).trans (by simp)

theorem barrier_bound (e : 0 ≤ ε) (l : 0 ≤ L) (p : 0 < q) (v : u ∈ little n r)
    (h : ∀ x ∈ little 0 r, x ∉ E → C.Good ε 0 x)
    (b : ∀ a b, t ∉ badLevels C E u (G.site a) (G.site b)) :
    ∃ D, Barrier (underside (readings G C) t) D ∧ D.card ≤ M := by
  choose z hz using fun i => G.nearest p (answer C t i)
  refine ⟨image z univ,?_,card_image_le.trans (by simp)⟩
  intro a ha c hc
  let A := value C ∘ chord u (G.site a) (G.site c)
  have g : value C (vertex u (G.site a)) < t := (mem_filter.mp ha).2
  have j : t ≤ value C (vertex u (G.site c)) :=
    le_of_not_gt fun w => hc (mem_filter.mpr ⟨mem_univ _,w⟩)
  have w : t ∈ Set.Icc (A 0) (A 1) := by
    simp only [A,Function.comp_apply,chord_zero,chord_one,Set.mem_Icc]
    exact ⟨g.le,j⟩
  obtain ⟨s,hs,r⟩ := intermediate_value_Icc zero_le_one
    (chord_lip C l v (G.site a) (G.site c)).continuousOn w
  have y := h _ (chord_in (a:=G.site a) (b:=G.site c) v hs)
    (fun d => b a c ⟨s,⟨hs,d⟩,r⟩)
  have x := center y (show value C (chord u (G.site a) (G.site c) s) = t from r)
  exact ⟨_,mem_image_of_mem z (mem_univ _),ArrayGrid.crossing e (hz _) hs x⟩

include G in
theorem scalar_cut (e : 0 ≤ ε) (l : 0 ≤ L) (p : 0 < q) (v : u ∈ little n r)
    (h : ∀ x ∈ little 0 r, x ∉ E → C.Good ε 0 x)
    (g : ∀ a : Grid r (n+1), vertex u a ∉ E)
    (b : ∀ a c : Grid r (n+1), ∀ᵐ s : ℝ ∂volume, chord u a c s ∉ E) :
    q ≤ M := by
  by_contra! a
  let Z := ⋃ i : Site q, ⋃ j : Site q, badLevels C E u (G.site i) (G.site j)
  have w : volume Z = 0 := measure_iUnion_null (fun i =>
    measure_iUnion_null (fun j => chord_null C l v (b _ _)))
  obtain ⟨t,z,s⟩ := median p (readings G C) Z w (fun t =>
    (ties_bound G e p (fun i => h _ (vertex_in v) (g _)) t).trans_lt a)
  obtain ⟨D,d,r⟩ := barrier_bound G (t:=t) e l p v h (fun i j r =>
    z (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,r⟩⟩))
  exact a.not_ge ((s D d).trans r)

end
end Channel.Square
