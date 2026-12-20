import Channel.QueryLottery
import Channel.QueryTest

/-! Side information with finite or standard Borel shared randomness.
The slice and chart preserve the closed-ball success predicate. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {d s m r k B M H : ℕ} {P : Problem d s m}
    {L ε δ p C J : ℝ}

lemma Joint.finite (l : 0 ≤ L) (F : Fin H → Code P k M L) : Joint F := by
  let G := fun v : Fin H × Vec d =>
    P.domain.piecewise (F v.1).analog (fun _ => 0) v.2
  refine ⟨⟨G,?_,fun i x hx => Set.piecewise_eq_of_mem _ _ _ hx⟩,
    measurable_from_prod_countable_right (fun i => (F i).tag),
    measurable_from_prod_countable_right (fun i => (F i).table)⟩
  apply measurable_from_prod_countable_right
  intro i
  have t : LipschitzOnWith ⟨L,l⟩ (F i).analog P.domain :=
    LipschitzOnWith.of_dist_le_mul (F i).speed
  exact t.continuousOn.measurable_piecewise continuousOn_const P.compact.isClosed.measurableSet

lemma Shared.lottery (l : 0 ≤ L) (w : Shared P k L ε δ p M H) :
    Lottery P k L ε δ p M := by
  obtain ⟨v,F,E,_,q,h⟩ := w
  refine ⟨Fin H,inferInstance,inferInstance,coins H,F,coins_prob v,Joint.finite l F,?_⟩
  intro x hx
  rw [coins_real,div_le_iff₀ (by exact_mod_cast v : (0:ℝ) < H)]
  refine le_trans ?_ (h x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have w : ¬ (F i).Good ε δ x := by
    simpa only [mem_filter,mem_univ,true_and,Set.mem_setOf_eq] using hi
  exact by_contra (fun e => w (q i x hx e))

theorem public_orders (A : Chart P r B C) (V : Slice P r J) (c : 1 ≤ C) (j : 1 ≤ J)
    (v : ContinuousOn P.value P.domain) (k : ℕ) (h : Admissible L ε δ p) :
    Order (Lottery P k L ε δ p) (riskPrice r k (1/ε) L δ p) (cost r B (smallCost r k) C J) := by
  have l := zero_le_one.trans h.slope
  have z := zero_le_one.trans (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p)
  refine transport (F:=fun t => Channel.Worst r k L t δ p)
    (F':=fun t => Channel.Lottery r k L t δ p) (risk_scalable _ _ l h.noise h.risk)
    z h.acc h.coarse (small_one r k) c j ?_
    (fun _ u w => Channel.public_orders r k (shifted h u w)) ?_ ?_
  · intro t u w
    exact (risk_scales r k (shifted h u w)).1.grow
      (zero_le_one.trans (risk_one r k ((one_le_div u).mpr w) L δ p)) (small_factor r k)
  · exact fun _ a => V.worst l (zero_le_one.trans j) h.acc.le (a.worst v h.noise)
  exact fun _ a => A.lottery l (zero_lt_one.trans_le c) h.acc.le a

variable (D : Pieces P ι)
include D

theorem Pieces.public_orders (k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L ε δ p : ℝ, Admissible L ε δ p →
      Order (Lottery P k L ε δ p) (riskPrice D.rank k (1/ε) L δ p) K := by
  obtain ⟨C,c,⟨A⟩⟩ := D.chart
  obtain ⟨J,j,⟨V⟩⟩ := D.slice
  exact ⟨_,cost_one _ _ _ _ _,fun _ _ _ _ h => Query.public_orders A V c j D.continuous k h⟩

omit [Nonempty ι] in
theorem Pieces.public_one (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (q : 0 ≤ p) (e : p ≤ 1)
    (b : d ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Lottery P k L ε 0 p 1 := by
  obtain ⟨J,c,⟨A⟩⟩ := D.ambient
  have j := zero_lt_one.trans_le c
  have w := Channel.lottery_one d (div_pos u j) ((div_le_one j).mpr (v.trans c)) l q e b
  exact A.lottery (zero_le_one.trans l) j u.le w

end
end Channel.Query
