import Proof.BitTruncate
import Proof.OriginalSampler
import Proof.Rejection

/-! A sampler using finite fair words for the perturbation and a fixed
integer width. Incomplete words reject the trial. The limiting sampler
has the original independent flip law. -/
namespace BD.Original
open Finset Filter Matrix Real Presentation.DetRange
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ} {A : Square n}

def afterWord (A : Square n) (k : ℕ) : Option (Flip.Table n) → Draw (Option Trial.Report)
  | none => Draw.pure none
  | some w => continueFrom k (Flip.draw A w)

def truncated (A : Square n) (k l : ℕ) : Draw (Option Trial.Report) :=
  (Draw.sample (readTable n l)).bind (afterWord A k)

def reward (A : Square n) (k : ℕ) (w : Flip.Table n) :=
  (continueFrom k (Flip.draw A w)).prob (outcome A k)

theorem truncated_eq (A : Square n) (k l : ℕ) :
    (truncated A k l).prob (outcome A k) = atDepth n l (reward A k) := by
  rw [truncated,Draw.bind_prob]
  change (∑ w, (Fintype.card (Tape n l):ℝ)⁻¹ *
    (afterWord A k (readTable n l w)).prob (outcome A k)) = _
  rw [←mul_sum,atDepth,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro w _
  cases q : readTable n l w
  · rw [afterWord,Draw.pure_prob]
    simp [outcome,flag]
  rfl

theorem limit [NeZero n] (h : cutoff ≤ n) (A : Square n) (k : ℕ) :
    Tendsto (fun l => (truncated A k l).prob (outcome A k)) atTop
      (nhds ((trial h k A).prob (outcome A k))) := by
  simp_rw [truncated_eq]
  rw [trial,Draw.bind_prob]
  exact all_events h (reward A k)

theorem finite_probability (p : Plan n k) (b : Binary A) (mx : A.det = (M n:ℤ)) :
    1/(2*attempts n) ≤ (truncated A k (precision n)).prob (outcome A k) := by
  haveI : NeZero n := ⟨by have := Flip.size p.initial; omega⟩
  have v := probability p b mx
  rw [trial,Draw.bind_prob] at v
  rw [truncated_eq,show 1/(2*attempts n) = 1/2 * (1/attempts n) by ring]
  exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (expectation_floor p.initial (reward A k) (fun _ => Draw.nn _ _))

theorem fixed_bits (h : Fair.threshold ≤ n) (b : Binary A) (mx : A.det = (M n:ℤ)) :
    let k := integerWidth n
    let μ := truncated A k (precision n)
    let pass := outcome A k
    order n k ≤ n + ⌈100000000000000*log (n:ℝ)⌉₊ ∧
    (∀ R, pass R → ∀ D : ℤ, 0 ≤ D → D ≤ (M n:ℤ) → Entry (order n k) D) ∧
    1/(2*attempts n) ≤ μ.prob pass ∧
    (∀ m, μ.misses pass m = (1-μ.prob pass)^m) ∧
    Tendsto (μ.misses pass) atTop (nhds 0) ∧
    (∑' m, μ.misses pass m) ≤ 2*attempts n := by
  have p := integer_plan h
  haveI : NeZero n := ⟨by have := Flip.size p.initial; omega⟩
  have s := finite_probability p b mx
  have pos := positive p.initial
  have a : 0 < 2 * attempts n := by positivity
  exact ⟨p.order_bound,(sampled p b mx).2.1,s,Draw.misses_eq _ _,
    Draw.no_stall _ _ ((one_div_pos.mpr a).trans_le s),Draw.expected_bound _ _ a s⟩

end
end BD.Original
