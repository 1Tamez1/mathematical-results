import Proof.Acceptance
import Proof.Retry

/-! Sampling until the first acceptance. The success event after exactly
m rejections is computed with m previous and one fresh observation. -/
namespace BD
open Real Finset Filter
open scoped Classical
noncomputable section

namespace Draw
universe u
variable {A : Type u} (μ : Draw A) (P Q : A → Prop)

def firstHit (m : ℕ) :=
  (μ.law.iid (Fin m)).E fun w =>
    μ.prob (fun x => (∀ i, ¬P (μ.out (w i))) ∧ P x ∧ Q x)

theorem firstHit_eq (m : ℕ) :
    μ.firstHit P Q m = μ.prob (fun x => P x ∧ Q x) * μ.misses P m := by
  rw [firstHit,misses,Law.prob,←Law.factor]
  apply congrArg (μ.law.iid (Fin m)).E
  funext w
  by_cases a : ∀ i, ¬P (μ.out (w i))
  · simp [a,flag]
  rw [flag_not _ a,mul_zero]
  exact μ.law.zero_prob (fun _ hw => a hw.1)

theorem firstHit_sum (p : 0 < μ.prob P) :
    HasSum (μ.firstHit P Q) (μ.prob (fun x => P x ∧ Q x) / μ.prob P) := by
  rw [funext (μ.firstHit_eq P Q),div_eq_mul_inv]
  exact (μ.expected P p).mul_left _

end Draw

namespace Distance
open BD.Fair
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

/-- The exact conditioned law agrees on every event with independent
fair rejections. The expected number drawn includes the accepted row. -/
theorem rejection (A : Pad X k) (i : Fin k) (Q : (Both X k → Bool) → Prop) :
    let μ := Draw.sample (id : (Both X k → Bool) → (Both X k → Bool))
    let P := far (prior A i)
    HasSum (μ.firstHit P Q) (pr (fun w => Q (draw A i w))) ∧
    Tendsto (μ.misses P) atTop (nhds 0) ∧ (∑' m, μ.misses P m) ≤ 12 := by
  let μ := Draw.sample (id : (Both X k → Bool) → (Both X k → Bool))
  let P := far (prior A i)
  have low : 1/12 ≤ μ.prob P := by
    rw [show μ = Draw.sample (id : (Both X k → Bool) → (Both X k → Bool)) from rfl,Draw.sample_prob]
    exact accepted A i
  have pos := (by norm_num : (0:ℝ) < 1/12).trans_le low
  refine ⟨?_,μ.no_stall P pos,μ.expected_bound P (by norm_num) low⟩
  have t := μ.firstHit_sum P Q pos
  unfold μ at t
  rw [Draw.sample_prob,Draw.sample_prob] at t
  rw [draw_law]
  exact t

end Distance
end
end BD
