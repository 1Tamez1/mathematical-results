import Channel.FullNet

/-! Choose an intermediate input at the midpoint of the forbidden
output interval. A nearby full grid then forces the sensitivity
bound, without any smoothness assumption on the tag. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

lemma between {x y : Vec r} (l : 0 ≤ L) (i : Fin k) (p : Cube x) (q : Cube y)
    {t : ℝ} (u : C.analog x i ≤ t) (v : t ≤ C.analog y i) :
    ∃ z, Cube z ∧ C.analog z i = t := by
  let f (s : ℝ) : Vec r := fun j => (1-s)*x j+s*y j
  have g : Continuous f := by unfold f; fun_prop
  have e : Set.MapsTo f (Set.Icc (0:ℝ) 1) (unitBox r) := by
    intro w s j
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr s.2) (p j).1) (mul_nonneg s.1 (q j).1),?_⟩
    unfold f
    linarith [mul_le_mul_of_nonneg_left (p j).2 (sub_nonneg.mpr s.2),
      mul_le_mul_of_nonneg_left (q j).2 s.1]
  have c : ContinuousOn (fun z => C.analog z i) (unitBox r) :=
    (continuous_apply _).comp_continuousOn (analog_lipschitz C l).continuousOn
  have w : f 0 = x := by ext; simp [f]
  have b : f 1 = y := by ext; simp [f]
  obtain ⟨s,a,h⟩ := intermediate_value_Icc zero_le_one (c.comp g.continuousOn e)
    (show t ∈ Set.Icc (C.analog (f 0) i) (C.analog (f 1) i) from by rw [w,b]; exact ⟨u,v⟩)
  exact ⟨_,e a,h⟩

theorem span (a : Entire C ε δ) (d : 0 < δ) (l : 0 ≤ L) (o : 0 < k)
    (q : 0 < m) (g : 1 ≤ (m+1:ℝ)*(2*δ)) (b : (m:ℝ)*(2*δ) < 1)
    (e : (n+1)^r = M*(m+1)^k)
    (p : 0 < h) (t : 2*ε < h) (u : (n:ℝ)*h ≤ 1) (v : 1 ≤ (n+1:ℝ)*h) :
    (m+1:ℝ)*(2*δ) < 1 + L*((n+1:ℝ)*h-1) := by
  let i : Fin k := ⟨0,o⟩
  let c := (1-2*δ+m*(2*δ))/2
  obtain ⟨f,w,_⟩ := near_grid p t u v (show Cube (0 : Vec r) from fun _ => ⟨le_rfl,zero_le_one⟩)
  have y := w.full a d g e
  obtain ⟨x,z,y₁,y₂⟩ := y.sides q d g b i
  obtain ⟨j,s,r⟩ := between (C:=C) (t:=c) l i (w.inside x) (w.inside z)
    (by unfold c; linarith) (by unfold c; linarith)
  obtain ⟨F,V,A,T⟩ := near_grid p t u v s
  have k := C.lip s (V.inside A) (show 0 ≤ radius n h from by unfold radius; linarith) T i
  have X := (V.full a d g e).outside q g b A i
  unfold c at r
  unfold radius at k
  rcases X with H|H <;> linarith [k.1,k.2]

end
end Channel.Saturation
