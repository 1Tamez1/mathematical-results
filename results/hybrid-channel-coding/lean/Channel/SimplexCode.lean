import Channel.SimplexSlice

/-! Even if every decoder output must lie on the simplex, the full
comparison to the cube holds. The converse allows arbitrary estimates. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

def Returns (A : Query.Code (task r) k M L) :=
  ∀ i b z, A.decode i b z ∈ probabilities r

def Strict (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∀ μ, Query.Prior (task r) μ → ∃ A : Query.Code (task r) k M L,
    Returns A ∧ Query.Pass A μ ε δ p

def Exact (r k : ℕ) (L ε δ : ℝ) (M : ℕ) :=
  ∃ A : Query.Code (task r) k M L, Returns A ∧ ∀ x ∈ probabilities r, A.Good ε δ x

lemma returns (l : 0 ≤ L) {F : RealCode r k M L} (q : Legal F) :
    Returns ((chart r).code F l q) := fun _ _ _ => restore_in _

lemma strict_worst (l : 0 ≤ L) (u : 0 ≤ ε)
    (w : Channel.Worst r k L (ε / (r+1:ℝ)) δ p M) : Strict r k L ε δ p (1*M) := by
  intro ν prior
  obtain ⟨G,q,E,b,z,g⟩ := w _ ((chart r).law prior)
  exact ⟨_,returns l q,(chart r).feature ⁻¹' E,(chart r).feature_meas b,
    (prob_event (chart r).feature_meas b).trans_le z,fun x v t =>
      (chart r).good G l q (by positivity) u v (g _ ((chart r).mem x v) t)⟩

lemma strict_all (l : 0 ≤ L) (u : 0 ≤ ε)
    (w : Channel.AllPoints r k L (ε / (r+1:ℝ)) δ M) : Exact r k L ε δ (1*M) := by
  obtain ⟨G,q,g⟩ := w
  exact ⟨_,returns l q,fun x v =>
    (chart r).good G l q (by positivity) u v (g _ ((chart r).mem x v))⟩

theorem returns_probability (r k : ℕ) (h : Admissible L ε δ p) :
    Order (Exact r k L ε δ) (allPrice r k (1/ε) L δ) (loss r k) ∧
    Order (Strict r k L ε δ p) (riskPrice r k (1/ε) L δ p) (loss r k) := by
  have t : 1 ≤ (r:ℝ)+1 := by simp
  have l := zero_le_one.trans h.slope
  constructor
  · refine transport (F:=fun y => Channel.AllPoints r k L y δ)
      (F':=fun y => Channel.AllPoints r k L y δ) (all_scalable _ _ l h.noise)
      (zero_le_one.trans (Fold.all_one _ _ _ _ _)) h.acc h.coarse (factor_one r k) t t
      (fun _ u v => all_scales r k (shifted h u v)) (fun _ u v => all_scales r k (shifted h u v))
      ?_ (fun _ w => strict_all l h.acc.le w)
    rintro M ⟨A,_,g⟩
    exact (slice r).all l (zero_le_one.trans t) h.acc.le ⟨A,g⟩
  have base := fun (y : ℝ) (u : 0 < y) (v : y ≤ 1) => (risk_scales r k (shifted h u v)).1
  refine transport (F:=fun y => Channel.Worst r k L y δ p)
    (F':=fun y => Channel.Worst r k L y δ p) (risk_scalable _ _ l h.noise h.risk)
    (zero_le_one.trans (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p))
    h.acc h.coarse (factor_one r k) t t base base ?_ (fun _ w => strict_worst l h.acc.le w)
  intro M g
  apply (slice r).worst l (zero_le_one.trans t) h.acc.le
  intro ν v
  obtain ⟨A,_,c⟩ := g ν v
  exact ⟨A,c⟩

end
end Channel.Simplex
