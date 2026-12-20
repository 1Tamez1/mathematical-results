import Channel.StarFiber

/-! A quarter-radius obstruction for the three-cube. A single fiber
of every continuous scalar needs four closed quarter-radius boxes. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {M : ℕ} {S : Finset (Vertex 3)} {ε t : ℝ} {f : Vec 3 → ℝ} {g : Fin M → Vec 3}

open Presentation.Mesh MeasureTheory

lemma Covered.tied {x : Vertex 3} (p : Covered f t g ε) (e : ε ≤ 1/4) (q : f (corner x) = t) :
    x ∈ shown g := by
  have v := slide_inside x x (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [slide_start] at v
  obtain ⟨j,h⟩ := p _ v q
  rw [← slide_start x x] at h
  have y := round_edge (by linarith : ε < 1/2) (Edge.same x) h
  exact mem_image.mpr ⟨j,mem_univ _,y.elim id id⟩

theorem quarter (v : ContinuousOn f (unitBox 3)) :
    ∃ t, ∀ (M : ℕ) (g : Fin M → Vec 3) (ε : ℝ), ε ≤ 1/4 → Covered f t g ε → 4 ≤ M := by
  obtain ⟨S,a,ha,b,hb,j,k,u,w⟩ := middle_cut (f ∘ corner)
  by_contra! p
  have e : Across S f (f (corner a)) :=
    fun x r y s => Or.inl ⟨u x r,k.trans (w y s)⟩
  have d : Across S f (f (corner b)) :=
    fun x r y s => Or.inl ⟨(u x r).trans k,w y s⟩
  obtain ⟨M,g,ε,q,h,l⟩ := p (f (corner a))
  obtain ⟨N,G,η,r,z,m⟩ := p (f (corner b))
  have o := e.forced v h q j (by omega)
  have i := d.forced v z r j (by omega)
  have a' : a ∈ shown g := h.tied q rfl
  have b' : b ∈ shown g := h.tied q (i.symm.trans o)
  have y := ((e.rods v h).fence q).three j ((shown_size g).trans (by omega))
  exact y.2.elim (fun t => mem_compl.mp hb (t b')) (fun t => mem_compl.mp (t a') ha)

theorem quarter_lower {L δ : ℝ} (l : 0 ≤ L) (d : 0 ≤ δ) (e : ε ≤ 1/4)
    (c : AllPoints 3 1 L ε δ M) : 4 ≤ M := by
  obtain ⟨C,_,h⟩ := c
  let f (x : Vec 3) := C.analog x 0
  have u : ContinuousOn f (unitBox 3) :=
    (continuous_apply _).comp_continuousOn (analog_lipschitz C l).continuousOn
  obtain ⟨t,g⟩ := quarter u
  refine g M (fun j => C.decode j (fun _ => t)) ε e (fun x v r => ⟨C.digital x,?_⟩)
  have w : (fun _ : Fin 1 => t) = C.analog x := by
    funext j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact r.symm
  rw [w]
  exact h _ v _ (Within.self _ d)

end
end Channel.Harper
