import Channel.Randomized

/-! Uniform finite seeds are a special case of the public model.
Conversely an actual pointwise guarantee implies a worst-prior code
without requiring a Borel projection. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {r k P M : ℕ} {L ε δ p : ℝ}

lemma Joint.of_countable [Countable Ω] [MeasurableSingletonClass Ω]
    {F : Ω → RealCode r k M L} (l : 0 ≤ L) (h : ∀ t, Legal (F t)) : Joint F := by
  refine ⟨?_,measurable_from_prod_countable_right (fun t => (h t).digital),
    measurable_from_prod_countable_right (fun t => (h t).decode)⟩
  apply measurable_from_prod_countable_right
  intro t
  exact ((analog_lipschitz (F t) l).continuousOn.comp_continuous
    (show Continuous (Query.clip (r:=r)) by unfold Query.clip; fun_prop) Query.clip_cube).measurable

def coins (P : ℕ) : Measure (Fin P) :=
  (P:ℝ≥0∞)⁻¹ • Measure.sum (fun i : Fin P => Measure.dirac i)

lemma coins_apply (E : Set (Fin P)) :
    coins P E = (P:ℝ≥0∞)⁻¹ * (univ.filter (fun i => i ∈ E)).card := by
  have b : MeasurableSet E := Set.to_countable E |>.measurableSet
  rw [coins,Measure.smul_apply,smul_eq_mul,Measure.sum_apply_of_countable,tsum_fintype]
  simp only [Measure.dirac_apply' _ b,Set.indicator_apply,Pi.one_apply,sum_boole]

lemma coins_prob (v : 0 < P) : IsProbabilityMeasure (coins P) := by
  constructor
  rw [coins_apply]
  simp only [Set.mem_univ,filter_true,card_univ,Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma coins_real (E : Set (Fin P)) :
    (coins P).real E = (univ.filter (fun i => i ∈ E)).card / (P:ℝ) := by
  rw [Measure.real,coins_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,div_eq_inv_mul]

theorem Shared.lottery (l : 0 ≤ L) (h : Shared r k L ε δ p M P) :
    Lottery r k L ε δ p M := by
  obtain ⟨F,z,g⟩ := h.public
  refine ⟨Fin P,inferInstance,inferInstance,coins P,F,coins_prob h.1,
    Joint.of_countable l z,fun x v => ?_⟩
  rw [coins_real,div_le_iff₀ (by exact_mod_cast h.1 : (0:ℝ) < P)]
  refine le_trans ?_ (g x v)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  simpa only [mem_filter,Set.mem_setOf_eq] using hi

lemma AllPoints.lottery (l : 0 ≤ L) (q : 0 ≤ p) (h : AllPoints r k L ε δ M) :
    Lottery r k L ε δ p M := (h.shared q).lottery l

lemma Shared.pad (h : Shared r k L ε δ p M P) (a : ℕ) (l : 0 ≤ L) :
    Shared r (k+a) L ε δ p M P := by
  obtain ⟨z,F,E,b,e,g,t⟩ := h
  exact ⟨z,fun i => padded (F i) a l,E,fun i => padded_legal (b i) a l,e,
    fun i x v w => padded_good (g i x v w) a l,t⟩

lemma Joint.pad {F : Ω → RealCode r k M L} (b : Joint F) (a : ℕ) (l : 0 ≤ L) :
    Joint (fun i => padded (F i) a l) := by
  refine ⟨?_,b.tag,?_⟩
  · have m : Measurable (extendZeros (k:=k) a) := by
      apply measurable_pi_lambda
      intro i
      cases i using Fin.addCases with
      | left i => simp only [extendZeros,Fin.addCases_left]; exact measurable_pi_apply _
      | right i => simp only [extendZeros,Fin.addCases_right]; exact measurable_const
    exact m.comp b.analog
  have v : Measurable (project k a) := measurable_pi_lambda _ fun i =>
    measurable_pi_apply (i.castAdd a)
  exact b.decode.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (v.comp (measurable_snd.comp measurable_snd))))

lemma Lottery.pad (h : Lottery r k L ε δ p M) (a : ℕ) (l : 0 ≤ L) :
    Lottery r (k+a) L ε δ p M := by
  obtain ⟨Y,ms,std,ρ,F,pr,b,g⟩ := h
  refine ⟨Y,ms,std,ρ,_,pr,b.pad a l,fun x hx => ?_⟩
  refine (measureReal_mono ?_).trans (g x hx)
  exact fun i v z => v (padded_good z a l)

theorem Lottery.atom {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {F : Ω → RealCode r k M L} (b : Joint F) (g : Actual F ρ ε δ p)
    (v : ¬AllPoints r k L ε δ M) (t : Ω) : ρ.real {t} ≤ p := by
  by_contra! h
  apply v
  refine ⟨F t,b.legal t,fun x hx => ?_⟩
  by_contra q
  exact h.not_ge ((measureReal_mono (Set.singleton_subset_iff.mpr q)).trans (g x hx))

end
end Channel
