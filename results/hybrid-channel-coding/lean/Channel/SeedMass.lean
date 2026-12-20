import Channel.SeedPartition
import Channel.EntropyOrder

/-! The first cardinality with total weight strictly greater than p.
A finite Borel recoding can preserve the obstruction at equality. -/
namespace Channel.Seed
open MeasureTheory Finset
open scoped ENNReal Classical
noncomputable section

variable {ι : Type} [MeasurableSpace ι] {ρ : Measure ι} [IsProbabilityMeasure ρ]
    {a p : ℝ} {b P : ℕ}

structure Critical (ρ : Measure ι) (p : ℝ) (b : ℕ) : Prop where
  small : ∀ S : Finset ι, S.card ≤ b → ρ.real S ≤ p
  witness : ∃ T : Finset ι, T.card = b+1 ∧ p < ρ.real T

omit [IsProbabilityMeasure ρ] in
lemma critical_of_finite (q : 0 ≤ p) (e : ∃ T : Finset ι, p < ρ.real T) :
    ∃ b, Critical ρ p b := by
  have g : ∃ n : ℕ, ∃ T : Finset ι, T.card = n ∧ p < ρ.real T := by
    obtain ⟨T,t⟩ := e
    exact ⟨_,T,rfl,t⟩
  have u := Nat.find_spec g
  cases h : Nat.find g with
  | zero =>
    rw [h] at u
    obtain ⟨T,v,t⟩ := u
    rw [card_eq_zero.mp v] at t
    simp at t
    exact (q.not_gt t).elim
  | succ b =>
    rw [h] at u
    refine ⟨b,fun S v => le_of_not_gt fun t => ?_,u⟩
    have w := (Nat.find_min' g (show ∃ T : Finset ι, T.card = S.card ∧ p < ρ.real T from
        ⟨S,rfl,t⟩)).trans v
    rw [h] at w
    exact (Nat.not_succ_le_self b) w

lemma critical_of_discrete [MeasurableSingletonClass ι] (h : DiscreteSeed ρ)
    (q : 0 ≤ p) (e : p < 1) : ∃ b, Critical ρ p b := by
  apply critical_of_finite q
  have t := h.total
  rw [ENNReal.tsum_eq_iSup_sum] at t
  have w : ENNReal.ofReal p < ⨆ T : Finset ι, ∑ i ∈ T, ρ {i} :=
    (ENNReal.ofReal_lt_one.mpr e).trans_eq t.symm
  obtain ⟨T,z⟩ := lt_iSup_iff.mp w
  refine ⟨T,(ENNReal.ofReal_lt_iff_lt_toReal q (measure_ne_top ρ _)).mp ?_⟩
  have j : (↑T : Set ι) = ⋃ i ∈ T, ({i} : Set ι) := by ext; simp
  rw [j,measure_biUnion_finset (fun _ _ _ _ t => Set.disjoint_singleton.mpr t)
    (fun _ _ => measurableSet_singleton _)]
  exact z

variable [MeasurableSingletonClass ι]

omit [IsProbabilityMeasure ρ] [MeasurableSingletonClass ι] in
lemma Critical.atoms (c : Critical ρ p b) :
    ∃ (T : Finset ι) (a : ℝ), 0 < a ∧ T.card = b+1 ∧ ∀ x ∈ T, a ≤ ρ.real {x} := by
  obtain ⟨T,h,v⟩ := c.witness
  obtain ⟨i,g,m⟩ := T.exists_min_image (fun x => ρ.real {x}) (card_pos.mp (by omega))
  refine ⟨T,_,?_,h,m⟩
  have q := c.small (T.erase i) (by rw [card_erase_of_mem g,h]; omega)
  have f : (T : Set ι) = ↑(T.erase i) ∪ ({i} : Set ι) := by
    rw [Set.union_comm,← Set.insert_eq,← coe_insert,insert_erase g]
  rw [f] at v
  have w := v.trans_le (measureReal_union_le _ _)
  linarith

/-- Replace a small cell by an unused point in T. The remaining large
cells are already covered by one point each. -/
lemma dominate {T : Finset ι} (h : T.card = b+1) (w : ∀ x ∈ T, a ≤ ρ.real {x})
    {f : ι → Fin P} (y : ∀ i, Light ρ a (f ⁻¹' {i})) (S : Finset (Fin P)) (v : S.card ≤ b) :
    ∃ U : Finset ι, U.card ≤ S.card ∧ ρ.real (f ⁻¹' (S:Set (Fin P))) ≤ ρ.real U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases z : ∃ i ∈ S, ρ.real (f ⁻¹' {i}) ≤ a
    · obtain ⟨i,hi,c⟩ := z
      have j := card_erase_of_mem hi
      obtain ⟨U,u,g⟩ := ih (S.erase i) (erase_ssubset hi) (by omega)
      obtain ⟨x,hx,t⟩ := exists_mem_notMem_of_card_lt_card (show U.card < T.card by omega)
      have e : (S : Set (Fin P)) = ↑(S.erase i) ∪ ({i} : Set (Fin P)) := by
        rw [Set.union_comm,← Set.insert_eq,← coe_insert,insert_erase hi]
      refine ⟨insert x U,by rw [card_insert_of_notMem t]; have := card_pos.mpr ⟨i,hi⟩; omega,?_⟩
      rw [e,Set.preimage_union,coe_insert,Set.insert_eq,Set.union_comm ({x} : Set ι),
        measureReal_union (μ:=ρ) (s₁:=(↑U : Set ι)) (Set.disjoint_singleton_right.mpr t)
          (measurableSet_singleton x)]
      exact (measureReal_union_le _ _).trans (add_le_add g (c.trans (w _ hx)))
    push_neg at z
    have e (i : Fin P) : ∃ x : ι, i ∈ S → f ⁻¹' {i} ⊆ {x} := by
      by_cases t : i ∈ S
      · obtain ⟨x,b⟩ := (y i).resolve_left (z i t).not_ge
        exact ⟨x,fun _ => b⟩
      obtain ⟨x,_⟩ := card_pos.mp (show 0 < T.card by omega)
      exact ⟨x,fun h => (t h).elim⟩
    choose g l using e
    refine ⟨S.image g,card_image_le,measureReal_mono ?_⟩
    intro x hx
    exact mem_image.mpr ⟨f x,hx,(show x = g (f x) from l _ hx rfl).symm⟩

omit [MeasurableSingletonClass ι] in
theorem Critical.compress [StandardBorelSpace ι] (c : Critical ρ p b) :
    ∃ P : ℕ, 0 < P ∧ ∃ f : ι → Fin P, Measurable f ∧
      ∀ S : Finset (Fin P), S.card ≤ b → ρ.real (f ⁻¹' (S:Set (Fin P))) ≤ p := by
  obtain ⟨T,a,v,h,w⟩ := c.atoms
  obtain ⟨P,z,f,m,y⟩ := finite_partition ρ v
  refine ⟨P,z,f,m,fun S u => ?_⟩
  obtain ⟨U,g,t⟩ := dominate h w y S u
  exact t.trans (c.small _ (g.trans u))

end
end Channel.Seed
