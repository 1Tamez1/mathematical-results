import Channel.MachineCube
import Channel.Statement

/-! Construction with a fixed table at all positive noise scales. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r k m P M : ℕ} {L ε δ p : ℝ}

def readerCost (r k : ℕ) :=
  max (smallCost r k) (max (Arithmetic.overheadFactor k (r-k)) (Unroll.loss r (k-r)))

lemma reader_one (r k : ℕ) : 1 ≤ readerCost r k :=
  (small_one r k).trans (le_max_left _ _)

lemma reader_factor (r k : ℕ) : factor r k ≤ readerCost r k :=
  (small_factor r k).trans (le_max_left _ _)

def ReaderOffer (r k : ℕ) (L ε δ p T : ℝ) :=
  ∃ M P, 0 < P ∧ PrivateWith (coins P) r k L ε δ p M ∧ (p = 0 → P = 1) ∧
    p*P ≤ readerCost r k ∧ (M:ℝ) ≤ readerCost r k*T

lemma reader_all (r k : ℕ) (h : Admissible L ε δ p) :
    ReaderOffer r k L ε δ p (allPrice r k (1/ε) L δ) := by
  obtain ⟨M,g,b⟩ := (all_scales r k h).2
  have l := zero_le_one.trans h.slope
  have t := (everywhere_iff l h.acc.le h.noise).mpr g
  refine ⟨M,1,Nat.one_pos,t.privateWith l h.risk _,fun _ => rfl,?_,?_⟩
  · simpa using h.half.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (reader_one r k))
  exact b.trans (mul_le_mul_of_nonneg_right (reader_factor _ _)
    (zero_le_one.trans (Fold.all_one _ _ _ _ _)))

lemma reader_plain (r : ℕ) (h : Admissible L ε δ p) :
    ReaderOffer r 0 L ε δ p (riskPrice r 0 (1/ε) L δ p) := by
  rw [riskPrice,if_pos rfl,← no_output_price r ((one_le_div h.acc).mpr h.coarse)
    h.slope h.noise h.bounded]
  exact reader_all r 0 h

lemma reader_positive (r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) (a : 0 < p) :
    ReaderOffer r k L ε δ p (riskPrice r k (1/ε) L δ p) := by
  rcases Nat.eq_zero_or_pos k with z|z
  · subst k
    exact reader_plain r h
  have ok : RangeOK L ε δ := ⟨h.slope,h.acc,d,h.bounded⟩
  have l := zero_le_one.trans h.slope
  rw [riskPrice,if_neg z.ne',if_neg d.ne']
  rcases lt_or_ge k r with e|e
  · rw [if_pos e]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e.le
    rw [add_tsub_cancel_left]
    have w : Arithmetic.overheadFactor k m ≤ readerCost (k+m) k := by
      rw [readerCost,add_tsub_cancel_left]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have v := Arithmetic.real_algorithm k m ok h.coarse h.risk h.half
    exact ⟨_,_,v.valid.pos,v.valid.privateWith l h.acc.le h.noise,fun q => (a.ne' q).elim,
      v.length.trans w,v.upper.trans (mul_le_mul_of_nonneg_right w
        (zero_le_one.trans (price_one _ _ _ _ _ _)))⟩
  rw [if_neg (not_lt.mpr e)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  have w : Unroll.loss r m ≤ readerCost r (r+m) := by
    rw [readerCost,add_tsub_cancel_left]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have v := Unroll.real_algorithm r m ok h.coarse
  have t := v.valid.everywhere l h.acc.le h.noise
  refine ⟨_,1,Nat.one_pos,t.privateWith l h.risk _,fun _ => rfl,?_,?_⟩
  · simpa using h.half.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (reader_one r (r+m)))
  exact v.upper.trans (mul_le_mul_of_nonneg_right w
    (zero_le_one.trans (Fold.all_one _ _ _ _ _)))

end
end Channel.Domain
