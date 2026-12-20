import Channel.PlanarExample
import Channel.MarkOrders
import Channel.BitBudget

/-! A genuinely intermediate phase where exactly one transmitted bit
is necessary and sufficient, even though the analytic price equals one.
No rate theorem is needed in the proof of either inequality. -/
namespace Channel.Planar
open Presentation.Mesh MeasureTheory
noncomputable section

variable {x : ℝ}

lemma account : Minimal.loss 2 1 2 1 = 25546752 := by
  have g : (3:ℕ).choose 2 = 3 := by decide
  have f : (2:ℕ).factorial = 2 := by decide
  norm_num [Minimal.loss,Minimal.inflation,rounding,hurdle,expense,f,g]

theorem two_codes (a : 25546752 ≤ x) :
    Shared 3 2 1 (1/x^2) (1/x^9) (1/x^8) 2 ⌈3*x^8⌉₊ := by
  have z : 1584 < x := by linarith
  have u := example_ok z
  have b : 0 < x := by linarith
  have t := (powers (show 1 ≤ x by linarith)).2.1
  have g : Minimal.loss 2 1 2 (2-2+1) * stagePrice 2 1 (1/(1/x^2)) 1
      (1/x^9) (1/x^8) 2 ≤ 1 := by
    rw [one_div_one_div,t,show 2-2+1 = (1:ℕ) by decide,account,mul_one_div,
      div_le_one b]
    exact a
  have c := Minimal.announce (by decide : 0 < 2) (by decide) u (by positivity) (by positivity) g
  have q : seedCount (2+1) 2 (1/x^8) = ⌈3*x^8⌉₊ := by
    rw [seedCount,show Nat.choose (2+1) 2 = 3 by decide,Nat.cast_ofNat,div_div_eq_mul_div,div_one]
  rw [q] at c
  exact c

lemma exact_of_shared {r k P : ℕ} {L ε δ p : ℝ} (h : Admissible L ε δ p)
    (z : ¬ UniformBudget r k L ε δ p 1) (c : Shared r k L ε δ p 2 P) :
    Domain.Mvol r k L ε δ p = 2 ∧ Mp r k L ε δ p = 2 ∧
    Mlot r k L ε δ p = 2 ∧ Mpub r k L ε δ p = 2 := by
  have a : Mpub r k L ε δ p ≤ 2 := min_le_code c.finite_public
  have v := min_spec (Q:=FinitePublic r k L ε δ p) ⟨_,c.finite_public⟩
  have w := v.lottery (zero_le_one.trans h.slope)
  have f : Mlot r k L ε δ p ≤ Mpub r k L ε δ p := min_le_code w
  have g := min_spec (Q:=Lottery r k L ε δ p) ⟨_,w⟩
  have b : Mp r k L ε δ p ≤ Mlot r k L ε δ p := min_le_code (g.worst h.acc.le h.noise)
  obtain ⟨_,_,u,_,t,_⟩ := Domain.sizes r k h
  have l : 1 < Domain.Mvol r k L ε δ p := lt_of_not_ge
    (fun q => z ((Domain.volume_iff h).mp (Domain.Budget.grow u.1 q)))
  omega

theorem exact_bit (a : 25546752 ≤ x) :
    let ε := 1/x^2
    let δ := 1/x^9
    let p := 1/x^8
    riskPrice 3 2 (1/ε) 1 δ p = 1 ∧
    Domain.Mvol 3 2 1 ε δ p = 2 ∧ Mp 3 2 1 ε δ p = 2 ∧
    Mlot 3 2 1 ε δ p = 2 ∧ Mpub 3 2 1 ε δ p = 2 := by
  have z : 1584 < x := by linarith
  exact ⟨by rw [one_div_one_div]; exact (powers (by linarith : 1 ≤ x)).2.2,
    exact_of_shared (example_ok z) (excluded z) (two_codes a)⟩

end
end Channel.Planar
