import Channel.Simplex
import Channel.QueryTest

/-! A finite redistribution test with probability-valued reconstructions
on every branch, and sharp one-symbol noiseless bounds. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r k M H : ℕ} {L ε δ p : ℝ}

theorem strict_one (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p)
    (b : r ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Strict r k L ε 0 p 1 ∧ minimum (Strict r k L ε 0 p) = 1 := by
  have t : 1 ≤ (r:ℝ)+1 := by simp
  have z := zero_lt_one.trans_le t
  have w := (noiseless_one r (div_pos u z) ((div_le_one z).mpr (v.trans t)) l q b).1
  have g : Strict r k L ε 0 p 1 := strict_worst (zero_le_one.trans l) u.le w
  refine ⟨g,single_message g (fun _ A => ?_)⟩
  obtain ⟨F,_⟩ := A _ (law_prior r)
  exact_mod_cast (show 1 ≤ _ from Nat.zero_lt_of_lt (F.digital 0).isLt)

def StrictFamily (r k : ℕ) (L ε δ p : ℝ) (M H : ℕ) :=
  0 < H ∧ ∃ (F : Fin H → Query.Code (task r) k M L) (E : Fin H → Set (Vec (r+1))),
    (∀ i, Returns (F i)) ∧ (∀ i, MeasurableSet (E i)) ∧
    (∀ i x, x ∈ probabilities r → x ∉ E i → (F i).Good ε δ x) ∧
    ∀ x ∈ probabilities r, hits E x ≤ p * H

lemma StrictFamily.worst (w : StrictFamily r k L ε δ p M H) :
    Strict r k L ε δ p M := by
  obtain ⟨u,F,E,b,m,g,q⟩ := w
  intro ν prior
  haveI := prior.1
  haveI : Nonempty (Fin H) := ⟨⟨0,u⟩⟩
  obtain ⟨i,v⟩ := select_set (μ:=ν) (p:=p) m
    (prior.2.mono fun x hx => by rw [Fintype.card_fin]; exact q x hx)
  exact ⟨F i,b i,E i,m i,v,g i⟩

lemma strict_shared (l : 0 ≤ L) (u : 0 ≤ ε)
    (w : Channel.Shared r k L (ε / (r+1:ℝ)) δ p M H) :
    StrictFamily r k L ε δ p (1*M) H := by
  obtain ⟨v,F,E,b,e,g,q⟩ := w
  refine ⟨v,fun i => (chart r).code (F i) l (b i),fun i => (chart r).feature ⁻¹' E i,
    fun i => returns l (b i),fun i => (chart r).feature_meas (e i),
    fun i x hx z => (chart r).good (F i) l (b i) (by positivity) u hx
      (g i _ ((chart r).mem x hx) z),fun x hx => q _ ((chart r).mem x hx)⟩

def familyLoss (r k : ℕ) := cost r 1 (smallCost r k) (r+1) (r+1)

theorem strict_families (r k : ℕ) (h : Admissible L ε δ p)
    (e : 0 < δ ∨ 0 < p ∨ k ≤ 1 ∨ r ≤ k) :
    Order (fun M => ∃ H, StrictFamily r k L ε δ p M H ∧ p*H ≤ smallCost r k)
      (riskPrice r k (1/ε) L δ p) (familyLoss r k) := by
  let T := fun t M => ∃ H, Channel.Shared r k L t δ p M H ∧ p*H ≤ smallCost r k
  have l := zero_le_one.trans h.slope
  have z := zero_le_one.trans (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p)
  refine transport (F:=fun t => Channel.Worst r k L t δ p) (F':=T)
    (risk_scalable r k l h.noise h.risk) z h.acc h.coarse (small_one _ _) (by simp) (by simp)
    (fun t u v => (risk_scales r k (shifted h u v)).1.grow
      (zero_le_one.trans (risk_one r k ((one_le_div u).mpr v) L δ p)) (small_factor _ _))
    (fun _ u v => finite_orders r k (shifted h u v) e) ?_ ?_
  · rintro _ ⟨_,w,_⟩
    apply (slice r).worst l (by positivity) h.acc.le
    intro ν v
    obtain ⟨A,_,g⟩ := w.worst _ v
    exact ⟨A,g⟩
  rintro _ ⟨H,w,b⟩
  exact ⟨H,strict_shared l h.acc.le w,b⟩

theorem finite_test (r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ)
    (a : Fixed (task r) ((slice r).synthetic k L ε δ) k L ε δ p M) :
    ∃ U H, StrictFamily r k L ε δ p U H ∧ p*H ≤ smallCost r k ∧ Strict r k L ε δ p U ∧
      (U:ℝ) ≤ familyLoss r k ^ 2 * M := by
  have t := (Query.finite_test (chart r) (slice r) (by simp) (by simp) k h d).1.1 M a
  obtain ⟨U,⟨H,f,v⟩,b⟩ := (strict_families r k h (Or.inl d)).2
  have u : 1 ≤ familyLoss r k := cost_one _ _ _ _ _
  refine ⟨U,H,f,v,f.worst,?_⟩
  rw [sq,mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left t (zero_le_one.trans u))

end
end Channel.Simplex
