import Channel.MarkBudget
import Channel.Blocked

/-! A sufficient margin on one actual stage eliminates all digital
fields except a choice of surviving subset. With a redundant set of
common survivors the digital alphabet can be reduced to a singleton. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory
noncomputable section

variable {k m j s : ℕ} {δ L ε p : ℝ}

theorem announce (u : 0 < j) (v : j ≤ k) (h : Admissible L ε δ p)
    (d : 0 < δ) (a : 0 < p)
    (w : loss k m j (k-j+1) * stagePrice k m (1/ε) L δ p j ≤ 1) :
    Shared (k+m) k L ε δ p (k.choose (k-j+1)) (seedCount (k+m) j p) := by
  obtain ⟨T⟩ := nominate u v
  apply construct T u v (Nat.succ_pos _) h.slope h.acc h.coarse d a
    (h.half.trans (by norm_num))
  rwa [stage_factor] at w

theorem silent (u : 0 < j) (e : 0 < s) (v : 2*(j-1)+s ≤ k)
    (h : Admissible L ε δ p) (d : 0 < δ) (a : 0 < p)
    (w : loss k m j s * ((1/ε)^m * ((1/ε)*δ*max 1 (1/(L*p^(1/(j:ℝ)))))^s) ≤ 1) :
    Shared (k+m) k L ε δ p 1 (seedCount (k+m) j p) ∧ Mp (k+m) k L ε δ p = 1 := by
  rw [one_div (j:ℝ)] at w
  have g : Shared (k+m) k L ε δ p 1 (seedCount (k+m) j p) :=
    construct (alone v) u (by omega) e h.slope h.acc h.coarse d a
      (h.half.trans (by norm_num)) w
  exact ⟨g,single_message g.worst (fun _ q => q.one)⟩

theorem first (v : 0 < k) (h : Admissible L ε δ p)
    (d : 0 < δ) (a : 0 < p)
    (w : loss k m 1 k * ((1/ε)^(k+m) * (δ*max 1 (1/(L*p)))^k) ≤ 1) :
    Shared (k+m) k L ε δ p 1 (seedCount (k+m) 1 p) ∧ Mp (k+m) k L ε δ p = 1 := by
  have g := announce (m:=m) (show 0 < 1 by decide) v h d a
  rw [stage_formula v,show k+m-1+1 = k+m by omega,show k-1+1 = k by omega,
    Nat.cast_one,div_one,Real.rpow_one,Nat.choose_self] at g
  exact ⟨g w,single_message (g w).worst (fun _ q => q.one)⟩

end
end Channel.Minimal
