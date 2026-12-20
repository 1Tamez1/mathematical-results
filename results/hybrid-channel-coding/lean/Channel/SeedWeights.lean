import Channel.SeedMass

/-! Noiseless order for a prescribed law with a finite set of mass
greater than p. This includes all discrete laws, with no bound on
the support size. The dimensional constants precede the seed law. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {ι : Type} [MeasurableSpace ι] {ρ : Measure ι} [IsProbabilityMeasure ρ]
    {r k P M b : ℕ} {L ε δ p : ℝ}

lemma Family.recode (w : Family r k P M b L ε δ) (l : 0 ≤ L)
    {f : ι → Fin P} (t : Measurable f)
    (h : ∀ S : Finset (Fin P), S.card ≤ b → ρ.real (f ⁻¹' (S:Set (Fin P))) ≤ p) :
    Budget ρ r k L ε δ p M := by
  obtain ⟨F,E,g,_,v,a⟩ := w
  have j := Joint.of_countable l g
  refine ⟨F ∘ f,⟨j.analog.comp ((t.comp measurable_fst).prodMk measurable_snd),
    j.tag.comp ((t.comp measurable_fst).prodMk measurable_snd),
    j.decode.comp ((t.comp measurable_fst).prodMk measurable_snd)⟩,fun x u => ?_⟩
  refine (measureReal_mono ?_).trans (h _ (a x u))
  intro i hi
  change f i ∈ univ.filter (fun j => x ∈ E j)
  exact mem_filter.mpr ⟨mem_univ _,by_contra fun e => hi (v (f i) x u e)⟩

lemma Critical.lower (c : Critical ρ p b) (l : 0 ≤ L)
    (u : 0 < ε) (d : 0 ≤ δ) (o : 0 < k) (v : Budget ρ r k L ε δ p M) :
    (1/ε)^(r-(b+1)*k) ≤ loss r * M := by
  obtain ⟨F,_,y⟩ := v
  obtain ⟨T,e,w⟩ := c.witness
  have z := heavy y l u d T w
  rw [e] at z
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by omega)
  exact bound o (code_one (F i)) z

theorem Critical.small_noise [StandardBorelSpace ι] (c : Critical ρ p b)
    (r : ℕ) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ, 0 ≤ δ → δ ≤ η →
      Order (Budget ρ r k L ε δ p) ((1/ε)^(r-(b+1)*k)) (factor r k) := by
  obtain ⟨P,z,f,t,h⟩ := c.compress
  refine ⟨_,(noise_spec r b z o u e).1,fun δ v w => ?_⟩
  have a := zero_le_one.trans l
  obtain ⟨T,H,B⟩ := Family.cost z o u e l w
  exact ⟨fun _ C => (c.lower a u v o C).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    T,H.recode a t h,B.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem Critical.noiseless [StandardBorelSpace ι] (c : Critical ρ p b)
    (r : ℕ) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L) :
    Order (Budget ρ r k L ε 0 p) ((1/ε)^(r-(b+1)*k)) (factor r k) := by
  obtain ⟨η,v,h⟩ := c.small_noise r o u e l
  exact h 0 le_rfl v.le

theorem discrete_order (r k : ℕ) (o : 0 < k) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
      (μ : Measure Y) [IsProbabilityMeasure μ], DiscreteSeed μ →
      ∀ p : ℝ, 0 ≤ p → p < 1 → ∃ b, Critical μ p b ∧
        ∀ L ε : ℝ, 1 ≤ L → 0 < ε → ε ≤ 1 →
          let T := (1/ε)^(r-(b+1)*k)
          let M := size μ r k L ε 0 p
          Budget μ r k L ε 0 p M ∧ T ≤ D*M ∧ (M:ℝ) ≤ D*T := by
  refine ⟨factor r k,factor_one _ _,?_⟩
  intro Y ms sy μ v d p q h
  obtain ⟨b,e⟩ := critical_of_discrete d q h
  exact ⟨b,e,fun L ε l u v => (e.noiseless r o u v l).minimum_bounds⟩

end
end Channel.Seed
