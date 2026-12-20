import Proof.DistanceSquare
import Proof.FairTransfer

/-! Literal distance-conditioned proof of the complete theorem. -/
namespace BD.Distance
open BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
noncomputable section

variable {n d : ℕ}

theorem transfer (h : threshold ≤ n) (hd : d ≤ M n) :
    Realized (n+50000*Flip.budget n) d :=
  transfer_of_square (a:=exponent) h (by decide) (twelve h) hd

theorem all_orders (h : 2 ≤ n) (hd : d ≤ M n) : Realized (n+added constant n) d :=
  all_orders_of (fun {_ _} => transfer) h hd

theorem interval_theorem :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ D : ℤ, 0 ≤ D → D ≤ (M n:ℤ) →
      ∃ (U : Square (n+⌈c * log (n:ℝ)⌉₊)) (s j : Fin (n+⌈c * log (n:ℝ)⌉₊)),
        Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D ∧ Binary (U.updateRow s (pick j)) ∧
        (U.updateRow s (pick j)).det = D := by
  have p : 0 < threshold := (show 0 < cutoff by decide).trans_le threshold_ge
  refine ⟨constant,by unfold constant; positivity,?_⟩
  intro n hn D lo hi
  have e : (D.toNat:ℤ) = D := Int.toNat_of_nonneg lo
  exact e ▸ realized_iff.mp (all_orders hn (d:=D.toNat) (by omega))

end
end BD.Distance
