import Proof.Independent
import Proof.ShortSupport
import Proof.Tails

/-! The sharper one-normal estimate (7), in all characteristics and
with any prescribed right-hand side represented by a translation. -/
namespace BD.Flip
open Real Submodule Module Finset Presentation.DetRange
open scoped Classical
noncomputable section

def singleAllowance (r : Rate) (l d : ℕ) : ℝ :=
  if l = 0 then 1 else (1 + (1-2*r.a)^d) / 2

lemma single_step (r : Rate) (l d : ℕ) :
    (1-2*r.a)*singleAllowance r (l+1) d + r.a*singleAllowance r l d ≤
    singleAllowance r (l+1) (d+1) := by
  have b : singleAllowance r l d ≤ 1 := by
    unfold singleAllowance
    split
    · exact le_rfl
    have := pow_le_one₀ (sub_nonneg.mpr r.half) (show 1-2*r.a ≤ 1 by linarith [r.pos]) (n:=d)
    linarith
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b r.pos))
  simp only [singleAllowance,Nat.succ_ne_zero,↓reduceIte,pow_succ]
  exact le_of_eq (by ring)

lemma chord {x : ℝ} (pos : 0 ≤ x) :
    exp (-(2*x)) ≤ 1 - 4/5 * min x 1 := by
  let y := min x 1
  have p : 0 ≤ y := le_min pos zero_le_one
  have b : y ≤ 1 := min_le_right _ _
  apply le_trans (exp_monotone (show -(2*x) ≤ -(2*y) by have l : y ≤ x := min_le_left _ _; linarith))
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have big : (1+y/2)^4 ≤ exp (2*y) := by
    apply (pow_to_exp (show 0 ≤ 1+y/2 by positivity)
      (show 1+y/2 ≤ exp (y/2) by linarith [add_one_le_exp (y/2)]) 4).trans
    rw [exp_le_exp]; norm_num; linarith
  change 1 ≤ (1-4/5*y) * exp (2*y)
  apply le_trans _ (mul_le_mul_of_nonneg_left big (by linarith))
  have red (k : ℕ) : y^(k+1) ≤ y := by
    rw [pow_succ]; exact mul_le_of_le_one_left p (pow_le_one₀ p b)
  have r2 : y^2 ≤ y := red 1
  have r3 : y^3 ≤ y := red 2
  have r4 : y^4 ≤ y := red 3
  have r5 : y^5 ≤ y := red 4
  have eq : (1-4/5*y) * (1+y/2)^4 = 1+y/80+(y-y^2)/10+7*(y-y^3)/10+
      27*(y-y^4)/80+(y-y^5)/20 := by ring
  rw [eq]; linarith

lemma one_exp (r : Rate) (s : ℕ) :
    (1 + (1-2*r.a)^s) / 2 ≤ exp (-(2/5 * min (r.a*s) 1)) := by
  have bound : (1-2*r.a)^s ≤ exp (-(2*(r.a*s))) := by
    apply (pow_to_exp (sub_nonneg.mpr r.half)
      (show 1-2*r.a ≤ exp (-(2*r.a)) by linarith [add_one_le_exp (-(2*r.a))]) s).trans
    rw [exp_le_exp]; linarith
  linarith only [bound.trans (chord (mul_nonneg r.pos (Nat.cast_nonneg _))),
    add_one_le_exp (-(2/5 * min (r.a*s) 1))]

theorem seven {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    (r : Rate) (x : X → ℤ) (b : ∀ i, Bit (x i)) (v y : X → K) :
    let s := (supp v).card
    let P := ((coin r).iid X).prob (fun w => (vec K (trial x w) + y) ⬝ᵥ v = 0)
    P ≤ (1 + (1-2*r.a)^s) / 2 ∧
    (1 + (1-2*r.a)^s) / 2 ≤ exp (-(2/5 * min (r.a*s) 1)) := by
  dsimp only
  refine ⟨?_,one_exp r _⟩
  have sp : Spread (orth v) (supp v).card 1 := by
    apply spread_one
    apply card_le_card
    intro i hi
    apply mem_outside.mpr
    intro e
    have zero : Pi.single i 1 ⬝ᵥ v = 0 := e
    exact (mem_filter.mp hi).2 (by simpa [single_dotProduct] using zero)
  have bd := conditional_bound r (singleAllowance r)
    (by intro l; unfold singleAllowance; split <;> norm_num)
    (by intro d; simp [singleAllowance]) (single_step r)
    x b (orth v) y ∅ (d:=(supp v).card) (by simp) sp
  exact bd

end
end BD.Flip
