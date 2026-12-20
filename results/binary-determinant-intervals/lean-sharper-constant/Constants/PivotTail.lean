import Constants.VaryMean

/-! No assumptions on any kernel support. Test all remaining
independent coordinates at the current stage of exposure. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]

theorem masked_pivots (r : Rate) (x : X → ℤ) (b : ∀ i, Bit (x i))
    (V : Submodule K (X → K)) (d : ℕ) (size : finrank K V + d ≤ Fintype.card X)
    (S : Finset X) (inside : ∀ i ∈ S, axis K i ∈ V) :
    ((coin r).iid X).prob (fun w => vec K (masked x S w) ∈ V) ≤ (1-r.a)^d := by
  induction d generalizing V S with
  | zero => rw [pow_zero];exact Law.prob_le _ _
  | succ d ih =>
    obtain ⟨i,hi⟩ := outside_exists V (by omega)
    have free : i ∉ S := fun h => hi (inside i h)
    let W := grow V (axis K i)
    have room : finrank K W + d ≤ Fintype.card X := by unfold W; rw [rank_grow hi];omega
    have old (j) (hj : j ∈ insert i S) : axis K j ∈ W := by
      rcases mem_insert.mp hj with rfl|e
      · exact mem_grow _ _
      exact le_grow _ _ (inside _ e)
    have q : 0 ≤ 1-r.a := by linarith [r.half]
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih W room _ old) q)
    unfold Law.prob
    rw [(coin r).resample i,←Law.factor]
    apply Law.mono
    intro w
    let y := vec K (masked x (insert i S) w)
    simp only [coin_E,(switch x S w free).1,(switch x S w free).2,vec_add,vec_single]
    have c := costs_one V hi y (b i)
    have g : flag (y ∈ V) ≤ flag (y ∈ W) := flag_mono (fun h => le_grow _ _ h)
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left g (sub_nonneg.mpr r.half))
      (mul_le_mul_of_nonneg_left c r.pos))
    change (1-2*r.a)*flag (y ∈ W) + r.a*flag (y ∈ W) ≤ (1-r.a)*flag (y ∈ W)
    exact le_of_eq (by ring)

theorem biased_pivots (r : Rate) (x : X → ℤ) (b : ∀ i, Bit (x i))
    (V : Submodule K (X → K)) (d : ℕ) (size : finrank K V + d ≤ Fintype.card X) :
    ((coin r).iid X).prob (fun w => vec K (trial x w) ∈ V) ≤ (1-r.a)^d :=
  masked_pivots r x b V d size ∅ (by simp)

variable {n t : ℕ} [NeZero n] {A : Square n} (r : Fin n → Rate)

def width (t : ℕ) (j : Fin n) := max (t+1) (n-j.val)

def checkBlock (Q : Test n) (t : ℕ) (j : Fin n) (x : Fin n → ℤ) :=
  finrank (FieldAt Q.p) Q.V + width t j ≤ n ∧ vec (FieldAt Q.p) x ∈ Q.V

def blocked (A : Square n) (t : ℕ) (i : Fin n) (k : slots n) (j : Fin n) (w : Table n) :=
  checkBlock (nextTest (line A) i k j w) t j (line A j (w j))

theorem pivot_tail (b : Binary A) {z : ℝ} (hz : 1 ≤ z) (u : Fin n → ℝ)
    (bound : ∀ j, (1-(r j).a)^(width t j) ≤ u j) :
    (vary r).prob (fun w => (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) t) ≤
      (n:ℝ)*((n*n+1 : ℝ)*(exp (∑ j, z*u j) / z^t)) := by
  let μ := vary r
  let U := exp (∑ j, z*u j) / z^t
  apply le_trans (b:=μ.prob (fun w => ∃ (i : Fin n) (k : slots n),
    t ≤ ((Ioi i).filter (fun j => blocked A t i k j w)).card))
  · apply Law.prob_mono
    rintro w ⟨nz,fail⟩
    obtain ⟨p,hp⟩ := not_forall.mp fail
    have low := lt_of_not_ge hp
    obtain ⟨i,fi,big⟩ := many_all p low
    obtain ⟨k,hk⟩ := failure_list (binary b w) nz p i fi
    refine ⟨i,k,big.trans (card_le_card ?_)⟩
    intro j hj
    obtain ⟨hi,hj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hi,?_⟩
    unfold blocked nextTest
    change listed (sample (line A) w) i k = some p at hk
    rw [hk]
    refine ⟨?_,hj⟩
    have rk := rows_rank_le (K:=PF p) (draw A w) (Iio j)
    rw [Fin.card_Iio] at rk
    have le := finrank_mono (rows_mono (K:=PF p) (A:=draw A w) (subset_univ (Iio j)))
    rw [←rank_over] at le
    rw [defect,Fintype.card_fin] at low
    change finrank (PF p) (rows (PF p) (draw A w) (Iio j)) + width t j ≤ n
    unfold width;omega
  apply le_trans (μ.index (a:=((n*n+1:ℝ)*U)) ?_) (by rw [Fintype.card_fin])
  intro i
  apply le_trans (μ.index (a:=U) ?_) (by simp [slots])
  intro k
  apply le_trans (many_tests _ (blocked A t i k) (Ioi i) u z hz _ ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hz) _)
    apply exp_monotone
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    exact mul_nonneg (zero_le_one.trans hz)
      ((pow_nonneg (by linarith [(r j).half] : 0 ≤ 1-(r j).a) _).trans (bound j))
  · intro j hj l _ lt w x
    unfold blocked
    rw [nextTest_seen (mem_Ioi.mp hj) lt.le,Function.update_of_ne lt.ne]
  intro j hj w
  simp only [blocked,nextTest_seen (mem_Ioi.mp hj) le_rfl,Function.update_self]
  apply le_trans _ (bound j)
  let Q := nextTest (line A) i k j w
  by_cases hv : finrank (FieldAt Q.p) Q.V + width t j ≤ n
  · apply le_trans _ (biased_pivots (r j) (A j) (b j) Q.V (width t j) (by rwa [Fintype.card_fin]))
    exact Law.prob_mono _ (fun _ x => x.2)
  rw [Law.zero_prob _ (fun _ x => hv x.1)]
  exact pow_nonneg (by linarith [(r j).half]) _

end
end BD.Optim.Flex
