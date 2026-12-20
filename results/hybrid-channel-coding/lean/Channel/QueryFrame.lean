import Channel.Piecewise

/-! Move the range of a bounded Lipschitz feature into the unit cube
without increasing distances. The inverse is Lipschitz on all of space. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {d r : ℕ} {S : Set (Vec d)}
  {f : Vec d → Vec r} {K : ℝ}

structure Frame (S : Set (Vec d)) (f : Vec d → Vec r) (C : ℝ) where
  feature : Vec d → Vec r
  undo : Vec r → Vec r
  feature_meas : Measurable feature
  undo_meas : Measurable undo
  mem : ∀ x ∈ S, Cube (feature x)
  nonexp : ∀ x ∈ S, ∀ y ∈ S, dist (feature x) (feature y) ≤ dist x y
  accuracy : ∀ x ∈ S, ∀ y, dist (f x) (undo y) ≤ C * dist (feature x) y

def wrap (B : ℝ) (x : Vec r) : Vec r := fun i => x i/(2*B) + 1/2
def unwrap (B : ℝ) (x : Vec r) : Vec r := fun i => 2*B*(x i-1/2)

lemma bounded_wrap (p : 0 < K) {x : Vec r} (v : ‖x‖ ≤ K) : Cube (wrap K x) := by
  intro i
  have b : |x i| ≤ K := (Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm x i).trans v)
  obtain ⟨l,u⟩ := abs_le.mp b
  rw [wrap]
  have z : 0 < 2*K := by positivity
  have t := (div_le_iff₀ z).mpr (show x i ≤ 1/2 * (2*K) by linarith)
  have w := (le_div_iff₀ z).mpr (show -(1/2) * (2*K) ≤ x i by linarith)
  constructor <;> linarith

lemma wrap_dist (p : 0 < K) (x y : Vec r) :
    dist (wrap K x) (wrap K y) ≤ dist x y / (2*K) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have t := dist_le_pi_dist x y i
  rw [Real.dist_eq] at t
  rw [Real.dist_eq,wrap,wrap,add_sub_add_right_eq_sub,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*K)]
  exact div_le_div_of_nonneg_right t (by positivity)

lemma undo_dist (p : 0 < K) (x y : Vec r) :
    dist (unwrap K x) (unwrap K y) ≤ (2*K)*dist x y := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have t := dist_le_pi_dist x y i
  rw [Real.dist_eq] at t
  rw [Real.dist_eq,unwrap,unwrap,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos (by positivity : 0 < 2*K)]
  exact mul_le_mul_of_nonneg_left t (by positivity)

lemma frame_exists (cs : IsCompact S) (cont : ContinuousOn f S)
    (bound : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ K * dist x y) :
    ∃ C : ℝ, 1 ≤ C ∧ Nonempty (Frame S f C) := by
  obtain ⟨D,v⟩ := cs.exists_bound_of_continuousOn cont
  let B := max (max 1 D) K
  have g : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have z : 0 < B := zero_lt_one.trans_le g
  have t : D ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have y : K ≤ B := le_max_right _ _
  let Y := S.piecewise (wrap B ∘ f) (fun _ => 0)
  have cw : Continuous (wrap B (r:=r)) := by unfold wrap; fun_prop
  have cu : Continuous (unwrap B (r:=r)) := by unfold unwrap; fun_prop
  have eq (x) (hx : x ∈ S) : Y x = wrap B (f x) := Set.piecewise_eq_of_mem _ _ _ hx
  refine ⟨2*B,by linarith,⟨Y,unwrap B,(cw.comp_continuousOn cont).measurable_piecewise
    continuousOn_const cs.isClosed.measurableSet,cu.measurable,?_,?_,?_⟩⟩
  · intro x hx
    rw [eq x hx]
    exact bounded_wrap z ((v x hx).trans t)
  · intro x hx a ha
    rw [eq x hx,eq a ha]
    refine (wrap_dist z _ _).trans ((div_le_iff₀' (by positivity)).mpr ?_)
    exact (bound _ hx _ ha).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  intro x hx a
  have e : unwrap B (Y x) = f x := by
    rw [eq x hx]
    funext l
    rw [unwrap,wrap,add_sub_cancel_right,mul_div_cancel₀ _ (by positivity : 2*B ≠ 0)]
  exact e ▸ undo_dist z (Y x) a

/-- Borel finite choice. The whole membership signature determines the
selected piece, including on common boundaries. -/
lemma label_exists {α : Type} [MeasurableSpace α] (D : ι → Set α)
    (h : ∀ i, MeasurableSet (D i)) :
    ∃ t : α → Fin (Fintype.card ι), Measurable t ∧
      ∀ x, (∃ i, x ∈ D i) → x ∈ D ((Fintype.equivFin ι).symm (t x)) := by
  let mask : α → ι → Bool := fun x i => if x ∈ D i then true else false
  let pick : (ι → Bool) → ι := fun v =>
    if w : ∃ i, v i = true then w.choose else Classical.arbitrary ι
  have g : Measurable mask :=
    measurable_pi_lambda _ fun i => Measurable.ite (h i) measurable_const measurable_const
  have v : Measurable ((Fintype.equivFin ι) ∘ pick) := Measurable.of_discrete
  refine ⟨_,v.comp g,?_⟩
  rintro x ⟨i,u⟩
  have w : ∃ j, mask x j = true := ⟨i,by simp [mask,u]⟩
  have q : mask x (pick (mask x)) = true := by
    rw [show pick (mask x) = w.choose from dif_pos w]
    exact w.choose_spec
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  simpa only [mask,ite_eq_left_iff,reduceCtorEq,imp_false,not_not] using q

end
end Channel.Query

