import Channel.PolicyPrior

/-! Theorem 1 with encoder rules and the good set jointly measurable
in the input and the prior, and one receiver independent of both. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set Hull
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

def LawAware (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ C : ProbabilityMeasure (X r) → Code r k M L, UsesLaws C ε δ p

def LawBlindReader (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ C : ProbabilityMeasure (X r) → Code r k M L, UsesLaws C ε δ p ∧
    ∀ a b, (C a).decoder = (C b).decoder

lemma LawBlindReader.lawAware (u : LawBlindReader r k L ε δ p M) :
    LawAware r k L ε δ p M :=
  u.imp fun _ h => h.1

lemma LawAware.everyLaw (u : LawAware r k L ε δ p M) :
    ForEveryLaw r k L ε δ p M := by
  obtain ⟨C,_,G,m,v⟩ := u
  intro ν w
  let a : ProbabilityMeasure (X r) := ⟨ν,w⟩
  exact ⟨C a,fiber G a,measurable_prodMk_left m,v a⟩

lemma LawBlindReader.fixed (u : LawBlindReader r k L ε δ p M) :
    FixedReader r k L ε δ p M := by
  obtain ⟨C,⟨_,G,m,v⟩,e⟩ := u
  let b : ProbabilityMeasure (X r) := ⟨volumeLaw r,by infer_instance⟩
  refine ⟨(C b).decoder,(C b).table,fun ν w => ?_⟩
  let a : ProbabilityMeasure (X r) := ⟨ν,w⟩
  exact ⟨C a,fiber G a,e a b,measurable_prodMk_left m,v a⟩

theorem Private.policy (u : Private r k L ε δ p M) (l : 0 ≤ L)
    (a : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) : LawBlindReader r k L ε δ p M := by
  obtain ⟨Y,m,c,ρ,b,F,j,e,g⟩ := u
  obtain ⟨f,_,v⟩ := g.policy j l a d q
  exact ⟨_,v,fun x y => e (f x) (f y)⟩

theorem policies (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p : ℝ, Admissible L ε δ p →
      let T := riskPrice r k (1/ε) L δ p
      Order (LawAware r k L ε δ p) T D ∧ Order (LawBlindReader r k L ε δ p) T D := by
  refine ⟨readerCost r k,reader_one _ _,fun L ε δ p h => ?_⟩
  have l := zero_le_one.trans h.slope
  obtain ⟨n,f,b⟩ := private_upper r k h
  have a := f.policy l h.acc.le h.noise h.risk
  have low (i : ℕ) (u : LawAware r k L ε δ p i) :
      riskPrice r k (1/ε) L δ p ≤ readerCost r k * i := by
    have v := (every_law_iff l h.acc.le h.noise).mp u.everyLaw
    exact ((risk_scales r k h).1.1 i v).trans
      (mul_le_mul_of_nonneg_right (reader_factor r k) (by positivity))
  exact ⟨⟨low,n,a.lawAware,b⟩,⟨fun i u => low i u.lawAware,n,a,b⟩⟩

theorem policies_test (r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) :
    let G := MG r k L ε δ p
    let B := Mp r k L ε δ p
    let V := minimum (LawAware r k L ε δ p)
    let W := minimum (LawBlindReader r k L ε δ p)
    let R := minimum (Private r k L ε δ p)
    G ≤ B ∧ B ≤ V ∧ V ≤ W ∧ W ≤ R ∧ (R:ℝ) ≤ readerCost r k * factor r k * G := by
  obtain ⟨_,f,_⟩ := private_upper r k h
  have l := zero_le_one.trans h.slope
  have u := min_spec (Q:=Private r k L ε δ p) ⟨_,f⟩
  have b := u.policy l h.acc.le h.noise h.risk
  have w := min_spec (Q:=LawBlindReader r k L ε δ p) ⟨_,b⟩
  have v := min_spec (Q:=LawAware r k L ε δ p) ⟨_,w.lawAware⟩
  obtain ⟨t,_,_,e,q,_⟩ := receiver_test r k h d
  exact ⟨t,min_le_code ((every_law_iff l h.acc.le h.noise).mp v.everyLaw),
    min_le_code w.lawAware,min_le_code b,(Nat.cast_le.mpr e).trans q⟩

end
end Channel.Domain
