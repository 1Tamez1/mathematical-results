import Channel.ReaderOrders
import Channel.AllTests

/-! The same single grid pays for an encoder with hidden randomness. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r k m P M : ℕ} {L ε δ p : ℝ}

theorem receiver_test (r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) :
    let G := MG r k L ε δ p
    let B := Mp r k L ε δ p
    let W := minimum (FixedReader r k L ε δ p)
    let R := minimum (Private r k L ε δ p)
    let U := minimum (PrivateFinite r k L ε δ p)
    let D := readerCost r k * factor r k
    G ≤ B ∧ B ≤ W ∧ W ≤ R ∧ R ≤ U ∧ (U:ℝ) ≤ D*G ∧
    ∃ M P, 0 < P ∧ PrivateWith (coins P) r k L ε δ p M ∧ (p = 0 → P = 1) ∧
      p*P ≤ D ∧ (M:ℝ) ≤ D*G := by
  obtain ⟨M,P,t,w,a,c,b⟩ := private_short r k h
  have v := (test_scales r k h d).1 _ (test_attained _ _ h)
  have g : (if p = 0 then allPrice r k (1/ε) L δ else riskPrice r k (1/ε) L δ p) =
      riskPrice r k (1/ε) L δ p := by
    split
    next q => exact (same_price _ _ ((one_le_div h.acc).mpr h.coarse) h.slope h.noise
      h.bounded (Or.inr ⟨q,d⟩)).symm
    rfl
  rw [g] at b
  have x := zero_le_one.trans (reader_one r k)
  have e := b.trans (mul_le_mul_of_nonneg_left v x)
  rw [← mul_assoc] at e
  have l := zero_le_one.trans h.slope
  have f : PrivateFinite r k L ε δ p M := ⟨P,t,w⟩
  have z := min_spec (Q:=PrivateFinite r k L ε δ p) ⟨_,f⟩
  have j := min_spec (Q:=Private r k L ε δ p) ⟨_,z.privateCode⟩
  have s := j.fixed l h.acc.le h.noise h.risk
  have i := min_spec (Q:=FixedReader r k L ε δ p) ⟨_,s⟩
  exact ⟨test_le_worst _ _ h,min_le_code ((every_law_iff l h.acc.le h.noise).mp i.everyLaw),
    min_le_code s,min_le_code z.privateCode,(Nat.cast_le.mpr (min_le_code f)).trans e,
    M,P,t,w,a,c.trans (le_mul_of_one_le_right x (factor_one r k)),e⟩

end
end Channel.Domain
