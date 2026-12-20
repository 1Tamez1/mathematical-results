import Channel.SliceCode
import Channel.Rescale

/-! Rate transfer for two nonexpanding coordinates. Only the accuracy is
changed. The sensitivity, noise and exception probability are preserved. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {d s m r k M B : ℕ} {L ε δ p C D J : ℝ} {μ : Measure (Vec d)}
  {P : Problem d s m}

def cost (r B : ℕ) (D C J : ℝ) :=
  max 1 (max (J^r * D) ((B:ℝ) * D * C^r))

lemma cost_one (r B : ℕ) (D C J : ℝ) : 1 ≤ cost r B D C J := le_max_left _ _

lemma transport {F F' : ℝ → ℕ → Prop} {G : ℕ → Prop} {T : ℝ → ℝ}
    (sc : Scalable r T) (z : 0 ≤ T (1/ε)) (u : 0 < ε) (v : ε ≤ 1)
    (base : 1 ≤ D) (c : 1 ≤ C) (j : 1 ≤ J)
    (down : ∀ t, 0 < t → t ≤ 1 → Order (F t) (T (1/t)) D)
    (up : ∀ t, 0 < t → t ≤ 1 → Order (F' t) (T (1/t)) D)
    (converse : ∀ M, G M → F (min 1 (J*ε)) M)
    (build : ∀ M, F' (ε/C) M → G (B*M)) :
    Order G (T (1/ε)) (cost r B D C J) := by
  have pos := zero_lt_one.trans_le c
  have pos' := zero_lt_one.trans_le j
  have d := zero_le_one.trans base
  constructor
  · intro M g
    have q : 0 < min 1 (J*ε) := lt_min zero_lt_one (by positivity)
    have h := (down _ q (min_le_left _ _)).1 _ (converse M g)
    have w : 1/ε ≤ J * (1 / min 1 (J*ε)) := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ u q,one_mul]
      exact min_le_right _ _
    have a := sc (by positivity) (by positivity) j w
    refine a.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hc : ε/C ≤ 1 := (div_le_one pos).mpr (v.trans c)
  obtain ⟨M,a,b⟩ := (up _ (div_pos u pos) hc).2
  have w : 1 / (ε/C) ≤ C * (1/ε) := by rw [one_div,inv_div,← mul_div_assoc,mul_one]
  have high := b.trans (mul_le_mul_of_nonneg_left (sc (by positivity) (by positivity) c w) d)
  refine ⟨_,build M a,?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) B)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) z

lemma shifted (h : Admissible L ε δ p) {t : ℝ} (u : 0 < t) (v : t ≤ 1) :
    Admissible L t δ p := ⟨h.slope,u,v,h.noise,h.bounded,h.risk,h.half⟩

def Fixed (P : Problem d s m) (μ : Measure (Vec d)) (k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ A : Code P k M L, Pass A μ ε δ p

def Comparable (P : Problem d s m) (r k : ℕ) (μ : Measure (Vec d)) (D : ℝ) :=
  1 ≤ D ∧ Prior P μ ∧ ∀ L ε δ p : ℝ, Admissible L ε δ p →
    Order (AllPoints P k L ε δ) (allPrice r k (1/ε) L δ) D ∧
    Order (Worst P k L ε δ p) (riskPrice r k (1/ε) L δ p) D ∧
    Order (Fixed P μ k L ε δ p) (riskPrice r k (1/ε) L δ p) D

theorem chart_slice (A : Chart P r B C) (V : Slice P r J) (c : 1 ≤ C) (j : 1 ≤ J)
    (k : ℕ) :
    Comparable P r k (V.law (uniform r)) (cost r B (factor r k) C J) := by
  have hard := V.prior (uniform_prior r)
  refine ⟨cost_one _ _ _ _ _,hard,?_⟩
  intro L ε δ p h
  have l := zero_le_one.trans h.slope
  have pn := zero_le_one.trans (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p)
  have base := fun (t : ℝ) (u : 0 < t) (v : t ≤ 1) => risk_scales r k (shifted h u v)
  have f := fun (t : ℝ) (u : 0 < t) (v : t ≤ 1) => all_scales r k (shifted h u v)
  have g : Order (Fixed P (V.law (uniform r)) k L ε δ p)
      (riskPrice r k (1/ε) L δ p) (cost r B (factor r k) C J) := by
    refine transport (F:=fun t => UniformBudget r k L t δ p)
      (F':=fun t => Channel.Worst r k L t δ p) (risk_scalable _ _ l h.noise h.risk)
      pn h.acc h.coarse (factor_one r k) c j
      (fun t u v => (base t u v).2) (fun t u v => (base t u v).1) ?_ ?_
    · rintro _ ⟨G,q⟩
      exact ⟨_,V.passes G l (zero_le_one.trans j) h.acc.le q⟩
    exact fun _ w => A.worst l (zero_lt_one.trans_le c) h.acc.le w _ hard
  exact ⟨by
    refine transport (F:=fun t => Channel.AllPoints r k L t δ)
      (F':=fun t => Channel.AllPoints r k L t δ) (all_scalable _ _ l h.noise)
      (zero_le_one.trans (Fold.all_one _ _ _ _ _)) h.acc h.coarse (factor_one r k) c j
      f f ?_ ?_
    · exact fun _ w => V.all l (zero_le_one.trans j) h.acc.le w
    exact fun _ w => A.all l (zero_lt_one.trans_le c) h.acc.le w,
    by
      refine transport (F:=fun t => Channel.Worst r k L t δ p)
        (F':=fun t => Channel.Worst r k L t δ p) (risk_scalable _ _ l h.noise h.risk)
        pn h.acc h.coarse (factor_one r k) c j
        (fun t u v => (base t u v).1) (fun t u v => (base t u v).1) ?_ ?_
      · exact fun _ w => V.worst l (zero_le_one.trans j) h.acc.le w
      exact fun _ w => A.worst l (zero_lt_one.trans_le c) h.acc.le w,
    g⟩

end
end Channel.Query

