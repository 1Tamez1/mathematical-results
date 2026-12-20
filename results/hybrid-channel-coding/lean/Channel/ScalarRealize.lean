import Channel.ScalarBlend

/-! Continuous realization of the finite hitting tables. The same
Borel decoder works at every seed. All noise vectors here have norm
at most zero. The exceptional set is tested before choosing a prior. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

lemma lower_radius (a : 1 < (n+1:ℝ)*(2*ε)) : radius n < ε := by
  apply (div_lt_iff₀ (by positivity : 0 < 2*((n+1:ℕ):ℝ))).mpr
  push_cast
  linarith

lemma Plan.tune (p : Plan exactly r n M) (u : 0 < ε) (v : ε ≤ 1) (a : 1 < (n+1:ℝ)*(2*ε)) :
    ∃ F : Node r n → ℝ, Fit F ε ∧ Display exactly F M := by
  obtain ⟨G,t,w⟩ := p
  have b := lower_radius a
  have z := sub_pos.mpr b
  refine ⟨_,⟨u,v,b,fun y => ?_⟩,shift w z⟩
  exact ⟨mul_nonneg z.le (t _).1,mul_le_of_le_one_right z.le (t _).2⟩

lemma Display.tags (h : Display exactly F M) (f : Fit F ε) :
    ∃ (G : Fin M → ℝ → Vec r) (m : ℝ × Vec r → Fin M), (∀ i, Measurable (G i)) ∧
      Measurable m ∧ ∀ t x, Cube x → Safe exactly F t x →
        Within ε x (G (m (t,x)) (atSeed F t x)) := by
  obtain ⟨G,w,g⟩ := h.decoder
  let S (i : Fin M) := {z : ℝ × Vec r | Within ε z.2 (G i (atSeed F z.1 z.2))}
  have s (i) : MeasurableSet (S i) := by
    simp only [S,within_dist f.positive.le]
    exact measurableSet_le (measurable_snd.dist ((w i).comp (atSeed_meas F))) measurable_const
  haveI : NeZero M := ⟨(Plan.positive (exactly:=exactly) (r:=r) (n:=n)
    ⟨F,fun a => ⟨(f.band _).1,(f.band _).2.trans
      ((sub_le_self _ (rad_pos _).le).trans f.coarse)⟩,h⟩).ne'⟩
  obtain ⟨m,b,v⟩ := Query.label_exists S s
  let e := (Fintype.equivFin (Fin M)).symm
  refine ⟨G,e ∘ m,w,(show Measurable e from Measurable.of_discrete).comp b,
    fun t x u a => v (t,x) ?_⟩
  obtain ⟨i,j,p,q,d⟩ := f.represented u a
  obtain ⟨k,y,t',z⟩ := g _ i j p
  exact ⟨k,show Within ε x (G k (atSeed F t x)) from by rw [z]; exact t'.within q d⟩

theorem Plan.realize (p : Plan exactly r n M) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1)
    (a : 1 < (n+1:ℝ)*(2*ε)) :
    ∃ C : ℝ → RealCode r 1 M L, Joint C ∧ Actual C Ray.shiftLaw ε 0 0 ∧
      (∀ s t, (C s).decode = (C t).decode) ∧ (exactly = true → ∀ t, Entire (C t) ε 0) := by
  obtain ⟨F,f,h⟩ := p.tune u v a
  obtain ⟨G,m,g,w,d⟩ := h.tags f
  let C (t : ℝ) : RealCode r 1 M L := {
    analog := fun x _ => atSeed F t x
    digital := fun x => m (t,x)
    decode := fun i z => G i (z 0)
    bounded := fun v _ => f.band_seed t v
    lip := by
      intro x y b _ _ i q _
      have e := ((within_dist i).mp q).trans (le_mul_of_one_le_left i l)
      exact ⟨(atSeed_lip F t x y).trans (add_le_add le_rfl e),
        (atSeed_lip F t y x).trans (add_le_add le_rfl ((dist_comm y x).le.trans e))⟩ }
  have works (t : ℝ) (x : Vec r) (b : Cube x) (q : Safe exactly F t x) :
      (C t).Good ε 0 x := by
    intro z b'
    rw [← dist_le_zero.mp ((within_dist le_rfl).mp b')]
    exact d _ _ b q
  refine ⟨C,⟨?_,w,?_⟩,?_,fun _ _ => rfl,fun c t x b => works t x b (Or.inl c)⟩
  · apply Ray.joint_analog
    exact measurable_pi_lambda _ (fun _ => atSeed_meas F)
  · have z : Measurable (fun t : Fin M × Vec 1 => G t.1 (t.2 0)) :=
      measurable_from_prod_countable_right (fun i => (g i).comp (measurable_pi_apply 0))
    exact z.comp measurable_snd
  intro x b
  have z : ∀ᵐ t ∂Ray.shiftLaw, (C t).Good ε 0 x :=
    (safe_ae exactly F x).mono fun t q => works t x b q
  rw [Measure.real,ae_iff.mp z,ENNReal.toReal_zero]

theorem Plan.lottery (p : Plan exactly r n M) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1)
    (a : 1 < (n+1:ℝ)*(2*ε)) : Lottery r 1 L ε 0 0 M := by
  obtain ⟨C,h,w,_⟩ := p.realize l u v a
  exact ⟨ℝ,inferInstance,inferInstance,_,C,Ray.shift_prob,h,w⟩

theorem Plan.all (p : Plan true r n M) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1)
    (a : 1 < (n+1:ℝ)*(2*ε)) : AllPoints r 1 L ε 0 M := by
  obtain ⟨C,h,_,_,w⟩ := p.realize l u v a
  exact ⟨C 0,h.legal _,w rfl 0⟩

end
end Channel.ScalarPlan
