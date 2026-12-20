import Channel.StarStep

/-! Every positive noise level forces at least four messages on the
three-cube below radius one half. This uses persistence of the same
tag across nearby readings, including noise on the boundary. -/
namespace Channel.GuardCut
open Finset Presentation.Mesh MeasureTheory Channel.Harper
open scoped Classical
noncomputable section

variable {M : ℕ} {S : Finset (Vertex 3)} {ε δ L t u : ℝ} {C : RealCode 3 1 M L}

lemma charged (e : ε < 1/2) (d : 0 ≤ δ) (a : Entire C ε δ) (x : Vertex 3) :
    x ∈ shown (screens C (value C (corner x))) := by
  have v := slide_inside x x (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [slide_start] at v
  obtain ⟨j,h⟩ := passed a d (corner x) v rfl
  rw [← slide_start x x] at h
  have y := round_edge e (Edge.same x) h
  simp only [slide_start] at y
  exact mem_image.mpr ⟨j,mem_univ _,y.elim id id⟩

theorem lower (l : 0 ≤ L) (e : ε < 1/2) (d : 0 < δ) (a : Entire C ε δ) : 4 ≤ M := by
  by_contra! h
  obtain ⟨S,x,hx,y,hy,j,k,p,q⟩ := middle_cut (value C ∘ corner)
  let A := value C (corner x)
  let B := value C (corner y)
  let P (t) := shown (screens C t) ⊆ S
  have v (t : ℝ) (i : A ≤ t) (b : t ≤ B) : Across S (value C) t :=
    fun z r w s => Or.inl ⟨(p z r).trans i,b.trans (q w s)⟩
  have r := (step a d.le l (v A le_rfl k) le_rfl (le_add_of_nonneg_right d.le)).fence e
  have s : P A :=
    ((r.three j ((shown_size _).trans (by omega))).2).resolve_right (fun g =>
      mem_compl.mp (g (charged e d.le a x)) hx)
  have f : P B := walk k d (P:=P) s fun t i b z u w o =>
    (step a d.le l (v t i b) w o).persist e j (by omega) z
  exact mem_compl.mp hy (f (charged e d.le a y))

theorem all_lower (l : 0 ≤ L) (e : ε < 1/2) (d : 0 < δ) (c : AllPoints 3 1 L ε δ M) :
    4 ≤ M := by
  obtain ⟨_,_,a⟩ := c
  exact lower l e d a

theorem volume (l : 1 ≤ L) (b : 0 ≤ ε) (e : ε < 1/2) (d : 0 < δ)
    (c : UniformBudget 3 1 L ε δ 0 M) : 4 ≤ M := by
  obtain ⟨_,w⟩ := c
  obtain ⟨_,_,_,_,f⟩ := w.extend_zero l b
  exact lower (zero_le_one.trans l) e (half_pos d)
    (f _ (half_pos d).le (half_lt_self d))

end
end Channel.GuardCut
