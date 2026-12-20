import Channel.FixedTransfer

/-! At fixed signal the only way to gain an unbounded factor would be
to let the success probability vanish. This remains true for public
randomization of both the tag and the receiver. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}
    {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}

def Public (ρ : Measure Y) (f : X r → X k) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ F : Y → Code r k M L, Coupled F ∧ (∀ t, (F t).signal = f) ∧ Pointwise F ρ ε δ p

lemma Full.public (a : Full f L ε δ M) (l : 0 ≤ L) (q : 0 ≤ p) (ρ : Measure Y) :
    Public ρ f L ε δ p M := by
  obtain ⟨C,c,h⟩ := a
  have b : Measurable C.signal :=
    (LipschitzWith.of_dist_le_mul (K:=⟨L,l⟩) C.speed).continuous.measurable
  exact ⟨fun _ => C,⟨b.comp measurable_snd,C.tag.comp measurable_snd,
    C.table.comp measurable_snd⟩,fun _ => c,fun x => by simpa [h x] using q⟩

theorem Public.laws [StandardBorelSpace Y] [IsProbabilityMeasure ρ]
    (a : Public ρ f L ε δ p M) (l : 0 ≤ L) (e : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Laws f L ε δ p M := by
  obtain ⟨F,c,t,w⟩ := a
  intro ν v
  obtain ⟨s,G,m,b,u⟩ := w.select c l e d q ν
  exact ⟨F s,G,t s,m,b,u⟩

theorem signal_exact_public [StandardBorelSpace Y] [IsProbabilityMeasure ρ]
    (l : 0 ≤ L) (e : 0 ≤ ε) : Public ρ f L ε 0 0 M ↔ Full f L ε 0 M :=
  ⟨fun h => (signal_exact_laws l e).mp (h.laws l e le_rfl le_rfl),fun h => h.public l le_rfl _⟩

def overhead (r k : ℕ) := factor r k * (2*2^(r-1+k))

lemma factor_bound (r k : ℕ) : factor r k ≤ overhead r k :=
  le_mul_of_one_le_right (zero_le_one.trans (factor_one r k))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))

lemma lists_lower (h : Admissible L ε δ p) (a : Lists f L ε δ p M) :
    allPrice r k (1/ε) L δ ≤ overhead r k*M := by
  have l := zero_le_one.trans h.slope
  obtain ⟨B,⟨C,_,w⟩,b,_⟩ := signal_packing l h.acc.le h.noise h.risk
    (h.half.trans_lt (by norm_num)) a
  have g : Everywhere r k L ε δ B := ⟨C,w⟩
  have t := (everywhere_iff l h.acc.le h.noise).mp g
  refine ((all_scales r k h).1 B t).trans ?_
  rw [overhead,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (factor_one r k))
  have s := mul_le_mul_of_nonneg_right h.half (Nat.cast_nonneg (α:=ℝ) B)
  linarith

lemma criterion_order (r k : ℕ) (h : Admissible L ε δ p) (Q : (X r → X k) → ℕ → Prop)
    (u : ∀ {f A}, Full f L ε δ A → Q f A) (d : ∀ {f A}, Q f A → Lists f L ε δ p A) :
    Order (fun A => ∃ f, Q f A) (allPrice r k (1/ε) L δ) (overhead r k) := by
  obtain ⟨M,a,v⟩ := (all_scales r k h).2
  obtain ⟨C,g⟩ := (everywhere_iff (zero_le_one.trans h.slope) h.acc.le h.noise).mpr a
  exact ⟨fun _ ⟨_,q⟩ => lists_lower h (d q),M,⟨C.signal,u ⟨C,rfl,g⟩⟩,v.trans
    (mul_le_mul_of_nonneg_right (factor_bound r k) (zero_le_one.trans (Fold.all_one _ _ _ _ _)))⟩

theorem orders (r k : ℕ) (h : Admissible L ε δ p) :
    let T := allPrice r k (1/ε) L δ
    let D := overhead r k
    1 ≤ D ∧ Order (fun M => ∃ f : X r → X k, Lists f L ε δ p M) T D ∧
      Order (fun M => ∃ f : X r → X k, Laws f L ε δ p M) T D ∧
      ∀ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
        (ρ : Measure Y), IsProbabilityMeasure ρ →
        Order (fun M => ∃ f : X r → X k, Public ρ f L ε δ p M) T D := by
  have l := zero_le_one.trans h.slope
  refine ⟨(factor_one _ _).trans (factor_bound _ _),
    criterion_order r k h (fun f => Lists f L ε δ p) (fun u => (u.laws h.risk).lists) id,
    criterion_order r k h (fun f => Laws f L ε δ p) (fun u => u.laws h.risk)
      (fun a => a.lists),?_⟩
  intro Y m s ρ i
  exact criterion_order r k h (fun f => Public ρ f L ε δ p)
    (fun u => u.public l h.risk ρ) (fun a => (a.laws l h.acc.le h.noise h.risk).lists)

end
end Channel.Fixed
