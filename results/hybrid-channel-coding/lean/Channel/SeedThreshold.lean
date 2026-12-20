import Channel.SeedWeights

/-! Exact number of seed values needed to achieve a specified power
of the resolution, including optimization over unequal probabilities.
The lower bound holds at every noise radius. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {ι : Type} [MeasurableSpace ι] {ρ : Measure ι} [IsProbabilityMeasure ρ]
    {r k m P M b : ℕ} {L ε δ p A : ℝ}

def required (r k m : ℕ) := (r-m-1)/k

lemma required_iff (o : 0 < k) : required r k m ≤ b ↔ r-(b+1)*k ≤ m := by
  rw [required,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul o]
  have z : 0 < (b+1)*k := by positivity
  change r-m-1 < (b+1)*k ↔ r-(b+1)*k ≤ m
  omega

def Affordable (μ : Measure ι) (r k m : ℕ) (L ε δ p A : ℝ) :=
  ∃ M, Budget μ r k L ε δ p M ∧ (M:ℝ) ≤ A*(1/ε)^m

lemma power_gap (n : 1 ≤ 1/ε) (w : loss r*A < 1/ε)
    (e : (1/ε)^b ≤ loss r*M) (f : (M:ℝ) ≤ A*(1/ε)^m) : b ≤ m := by
  by_contra! h
  have t := (pow_le_pow_right₀ n h).trans (e.trans
    (mul_le_mul_of_nonneg_left f (zero_le_one.trans (loss_one r))))
  rw [pow_succ',← mul_assoc] at t
  exact w.not_ge (le_of_mul_le_mul_right t (zero_lt_one.trans_le (one_le_pow₀ n)))

lemma Affordable.cap (f : Affordable ρ r k m L ε δ p A)
    (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 0 ≤ L) (v : 0 ≤ δ)
    (w : loss r*A < 1/ε) (q : 0 ≤ p) :
    ∀ T : Finset ι, T.card ≤ required r k m → ρ.real T ≤ p := by
  obtain ⟨M,z,t⟩ := f
  intro T a
  by_contra! h
  obtain ⟨b,c⟩ := critical_of_finite q ⟨T,h⟩
  have y := power_gap ((one_le_div u).mpr e) w (c.lower l u v o z) t
  exact h.not_ge (c.small _ (a.trans ((required_iff o).mpr y)))

theorem affordable_iff [StandardBorelSpace ι] (g : DiscreteSeed ρ)
    (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (w : loss r*A < 1/ε) (j : (k:ℝ) ≤ A) (q : 0 ≤ p) (h : p < 1) :
    Affordable ρ r k m L ε 0 p A ↔
      ∀ T : Finset ι, T.card ≤ required r k m → ρ.real T ≤ p := by
  refine ⟨fun f => f.cap o u e (zero_le_one.trans l) le_rfl w q,fun v => ?_⟩
  obtain ⟨b,c⟩ := critical_of_discrete g q h
  have y : required r k m ≤ b := by
    obtain ⟨T,a,z⟩ := c.witness
    exact Nat.le_of_not_gt fun t => z.not_ge (v T (by omega))
  obtain ⟨P,z,f,t,s⟩ := c.compress
  obtain ⟨M,B,C⟩ := Family.cost z o u e l (noise_spec r b z o u e).1.le
  exact ⟨_,B.recode (zero_le_one.trans l) t s,C.trans
    (mul_le_mul j (pow_le_pow_right₀ ((one_le_div u).mpr e) ((required_iff o).mp y))
      (by positivity) ((Nat.cast_nonneg _).trans j))⟩

lemma mass_sum (μ : Measure (Fin P)) [IsProbabilityMeasure μ] (S : Finset (Fin P)) :
    μ.real S = ∑ i ∈ S, μ.real {i} := by
  have q : (↑S : Set (Fin P)) = ⋃ i ∈ S, ({i} : Set (Fin P)) := by ext; simp
  rw [q,measureReal_biUnion_finset (μ:=μ) (fun _ _ _ _ t => Set.disjoint_singleton.mpr t)
    (fun _ _ => measurableSet_singleton _)]

lemma average (μ : Measure (Fin P)) [IsProbabilityMeasure μ] (a : 0 < P) (h : p < 1)
    (v : ∀ T : Finset (Fin P), T.card ≤ b → μ.real T ≤ p) : (b:ℝ) ≤ p*P := by
  haveI : NeZero P := ⟨a.ne'⟩
  have c : b ≤ P := le_of_not_gt fun z => h.not_ge
    (by simpa using v univ (by rw [card_univ,Fintype.card_fin]; exact z.le))
  let f (i : Fin P) (j : Fin b) := Fin.castLE c j + i
  have G (i : Fin P) : (∑ j, μ.real {f i j}) ≤ p := by
    have e : Function.Injective (f i) := (add_left_injective i).comp (Fin.castLE_injective c)
    have t := v (univ.image (f i)) (card_image_le.trans (by simp))
    rwa [mass_sum,sum_image e.injOn] at t
  have z (j : Fin b) : (∑ i, μ.real {f i j}) = 1 := by
    have t := Equiv.sum_comp (Equiv.addLeft (Fin.castLE c j)) (fun i => μ.real {i})
    rw [← mass_sum,coe_univ,measureReal_univ_eq_one] at t
    exact t
  have t := sum_le_sum (s:=univ) (fun i _ => G i)
  rw [sum_comm] at t
  simpa only [z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_comm p] using t

/-- Unequal weights cannot reduce the required support. A uniform family
works right at the boundary, with an explicit positive noise margin. -/
theorem sharp (a : 0 < P) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (w : loss r*A < 1/ε) (j : (k:ℝ) ≤ A) (q : 0 ≤ p) (h : p < 1)
    (d : 0 ≤ δ) (v : δ ≤ noise r k P (required r k m) ε) :
    let B := required r k m
    ((∃ (μ : Measure (Fin P)), IsProbabilityMeasure μ ∧ Affordable μ r k m L ε δ p A) ↔
      (B:ℝ) ≤ p*P) ∧
    (Affordable (coins P) r k m L ε δ p A ↔ (B:ℝ) ≤ p*P) := by
  have low (μ : Measure (Fin P)) (t : IsProbabilityMeasure μ)
      (f : Affordable μ r k m L ε δ p A) :=
    average μ a h (f.cap o u e (zero_le_one.trans l) d w q)
  have high (x : (required r k m:ℝ) ≤ p*P) : Affordable (coins P) r k m L ε δ p A := by
    obtain ⟨M,g,t⟩ := Family.cost a o u e l v
    exact ⟨_,of_shared (g.shared a x) (zero_le_one.trans l),t.trans
      (mul_le_mul j (pow_le_pow_right₀ ((one_le_div u).mpr e) ((required_iff o).mp le_rfl))
        (by positivity) ((Nat.cast_nonneg _).trans j))⟩
  exact ⟨⟨fun ⟨μ,t,f⟩ => low μ t f,fun t => ⟨_,coins_prob a,high t⟩⟩,
    low _ (coins_prob a),high⟩

def least (r k m : ℕ) (p : ℝ) := max 1 ⌈(required r k m:ℝ)/p⌉₊

theorem least_support (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (w : loss r*A < 1/ε) (j : (k:ℝ) ≤ A) (q : 0 < p) (h : p < 1) :
    IsLeast {P : ℕ | 0 < P ∧ ∃ (μ : Measure (Fin P)), IsProbabilityMeasure μ ∧
      Affordable μ r k m L ε 0 p A} (least r k m p) := by
  have t (P : ℕ) (a : 0 < P) := (sharp a o u e l w j q.le h le_rfl
    (noise_spec r (required r k m) a o u e).1.le).1
  have z : 0 < least r k m p := Nat.zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨⟨z,(t _ z).mpr ?_⟩,?_⟩
  · rw [← div_le_iff₀' q,← Nat.ceil_le]
    exact le_max_right _ _
  rintro P ⟨a,f⟩
  exact max_le a (Nat.ceil_le.mpr ((div_le_iff₀' q).mpr ((t P a).mp f)))

end
end Channel.Seed
