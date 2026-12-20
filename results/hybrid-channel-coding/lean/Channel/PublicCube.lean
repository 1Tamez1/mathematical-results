import Channel.Coupled
import Channel.Literal
import Channel.UniformGap

/-! All public criteria on the literal source cube. The general
standard Borel seed has the worst-prior order. Uniform finite seeds
have that order at positive risk and equal the all-points minimum
exactly at zero risk. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {r k M P : ℕ} {L ε δ p : ℝ}

def Randomized (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (ρ : Measure Y), IsProbabilityMeasure ρ ∧ PublicBudget ρ r k L ε δ p M

def UniformSeed (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ P, 0 < P ∧ PublicBudget (coins P) r k L ε δ p M

lemma randomized_iff (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    Randomized r k L ε δ p M ↔ Lottery r k L ε δ p M := by
  constructor
  · rintro ⟨Y,m,c,ρ,b,w⟩
    obtain ⟨F,z,v⟩ := (public_iff l u d).mp w
    exact ⟨Y,m,c,ρ,F,b,z,v⟩
  rintro ⟨Y,m,c,ρ,F,b,z,v⟩
  exact ⟨Y,m,c,ρ,b,(public_iff l u d).mpr ⟨F,z,v⟩⟩

lemma uniform_iff (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    UniformSeed r k L ε δ p M ↔ FinitePublic r k L ε δ p M := by
  unfold UniformSeed FinitePublic
  apply exists_congr
  intro P
  apply and_congr_right
  intro a
  haveI := coins_prob a
  exact (public_iff l u d).trans (Seed.uniform_iff a l)

lemma shared_iff (a : 0 < P) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    PublicBudget (coins P) r k L ε δ p M ↔ Shared r k L ε δ p M P := by
  haveI := coins_prob a
  exact (public_iff l u d).trans (Seed.shared_iff a l u d q)

theorem uniform_zero (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    UniformSeed r k L ε δ 0 M ↔ Everywhere r k L ε δ M := by
  rw [uniform_iff l u d,finite_public_zero,everywhere_iff l u d]

lemma short (r k : ℕ) (h : Admissible L ε δ p) :
    let T := if p = 0 then allPrice r k (1/ε) L δ else riskPrice r k (1/ε) L δ p
    ∃ M P, 0 < P ∧ PublicBudget (coins P) r k L ε δ p M ∧ (p = 0 → P = 1) ∧
      p*P ≤ smallCost r k ∧ (M:ℝ) ≤ smallCost r k*T := by
  have l := zero_le_one.trans h.slope
  dsimp only
  rcases h.risk.eq_or_lt with q|q
  · rw [if_pos q.symm]
    obtain ⟨M,g,b⟩ := (all_scales r k h).2
    have e := (zero_le_one.trans (factor_one r k)).trans (small_factor r k)
    refine ⟨M,1,Nat.one_pos,(shared_iff Nat.one_pos l h.acc.le h.noise h.risk).mpr
      (g.shared h.risk),fun _ => rfl,by rw [← q,zero_mul]; exact e,?_⟩
    exact b.trans (mul_le_mul_of_nonneg_right (small_factor _ _)
      (zero_le_one.trans (Fold.all_one _ _ _ _ _)))
  rw [if_neg q.ne']
  obtain ⟨M,P,g,c,w⟩ := finite_upper r k h (Or.inr (Or.inl q))
  exact ⟨M,P,g.1,(shared_iff g.1 l h.acc.le h.noise h.risk).mpr g,
    fun z => False.elim (q.ne' z),c,w⟩

theorem public_main (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p : ℝ,
    1 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 ≤ p → p ≤ 1/2 →
    let T := riskPrice r k (1/ε) L δ p
    let H := if p = 0 then allPrice r k (1/ε) L δ else T
    let R := Mlot r k L ε δ p
    let S := Mpub r k L ε δ p
    IsLeast {M | Randomized r k L ε δ p M} R ∧
    IsLeast {M | UniformSeed r k L ε δ p M} S ∧
    Mp r k L ε δ p ≤ R ∧ R ≤ S ∧ S ≤ Mall r k L ε δ ∧
    T ≤ D*R ∧ (R:ℝ) ≤ D*T ∧ H ≤ D*S ∧ (S:ℝ) ≤ D*H ∧
    (p = 0 → S = Mall r k L ε δ) ∧
    ∃ M P, 0 < P ∧ PublicBudget (coins P) r k L ε δ p M ∧ (p = 0 → P = 1) ∧
      p*P ≤ D ∧ (M:ℝ) ≤ D*H := by
  refine ⟨smallCost r k,small_one r k,?_⟩
  intro L ε δ p l e v d b a q
  have h : Admissible L ε δ p := ⟨l,e,v,d,b,a,q⟩
  have t := zero_le_one.trans l
  obtain ⟨R,x,y⟩ := (public_orders r k h).minimum_bounds
  obtain ⟨M,P,g,z,w,u,o⟩ := short r k h
  have A := ((Mall_attained r k δ l e v).shared a).finite_public
  have S : FinitePublic r k L ε δ p (Mpub r k L ε δ p) :=
    min_spec ⟨_,A⟩
  have f := (uniform_iff t e.le d).mp (show UniformSeed r k L ε δ p M from ⟨P,g,z⟩)
  have W : p = 0 → Mpub r k L ε δ p = Mall r k L ε δ := fun b => by
    subst p
    exact finite_size_zero r k L ε δ
  refine ⟨⟨(randomized_iff t e.le d).mpr R,fun _ H =>
    min_le_code ((randomized_iff t e.le d).mp H)⟩,
    ⟨(uniform_iff t e.le d).mpr S,fun _ H => min_le_code ((uniform_iff t e.le d).mp H)⟩,
    min_le_code (R.worst e.le d),min_le_code (S.lottery t),min_le_code A,
    x,y,?_,(Nat.cast_le.mpr (min_le_code f)).trans o,W,M,P,g,z,w,u,o⟩
  dsimp only
  split
  next b' =>
    rw [W b']
    exact (all_scales r k h).minimum_bounds.2.1.trans
      (mul_le_mul_of_nonneg_right (small_factor _ _) (by positivity))
  exact (public_orders r k h).1 _ (S.lottery t)

end
end Channel.Domain
