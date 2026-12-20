import Proof.FairScale
import Proof.FlipConclusion

/-! The final square, with the stated order, integer prime ranks,
explicit power, and a finite threshold for the Fourier proof. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
noncomputable section

def exponent : ℕ := 8000000001

variable {n : ℕ}

lemma polynomial (h : cutoff ≤ n) :
    2 * exp (3*Flip.clock n) * (2:ℝ)^(width n) ≤ (n:ℝ)^exponent := by
  have p := Flip.real_pos h
  have u := times_exp (by norm_num) (exp_pos (3*Flip.clock n)).le two_exp le_rfl
  apply (times_exp (by positivity) (by positivity) u
    (pow_to_exp (by norm_num) two_exp (width n))).trans
  rw [←exp_log (by positivity : 0 < (n:ℝ)^exponent),
    log_pow,exp_le_exp]
  have e : (exponent:ℝ) = 8000000001 := by norm_num [exponent]
  rw [e]
  unfold Flip.clock
  linarith [width_log h,Flip.log4 h]

theorem from_rows {b : ℤ} {a : ℕ} (h : threshold ≤ n)
    (power : 2 * exp (3*Flip.clock n) * (b:ℝ)^(width n) ≤ (n:ℝ)^a)
    (rows : ∀ {H : Pad (Fin n) (width n)}, Binary H → ready H → H.det ≠ 0 →
      PrimRows H (topSet (Fin n) (Fin (width n))) →
      FewShort H (topSet (Fin n) (Fin (width n))) (Flip.m n) Flip.L →
      ∃ G : Pad (Fin n) (width n), Binary G ∧ G.det ≠ 0 ∧
        (∀ j : Fin n, G (Sum.inl j) = H (Sum.inl j)) ∧
        |H.det| ≤ b^(width n) * |G.det| ∧ deficiency G (Flip.L+40)) :
    ∃ G : Square (n+width n), Binary G ∧ G.det ≠ 0 ∧
      (∀ p : Nat.Primes, n+width n ≤ (G.map (Int.castRingHom (ZMod p.val))).rank + 240) ∧
      M n ≤ n^a * G.det.natAbs := by
  have hn := threshold_ge.trans h
  haveI : NeZero n := ⟨by have := Flip.size hn; omega⟩
  obtain ⟨B,binary,nz,short,d,ret⟩ := Flip.nine hn
  obtain ⟨C,c,prim,short'⟩ := append_columns hn binary nz d short
  let H := start B C
  have u : ready H := fun j => start_bot _ _ (bot_right j)
  have bin : Binary H := binary_blocks binary c binary_zero binary_one
  have z : H.det ≠ 0 := (start_det (A:=B) C).trans_ne nz
  obtain ⟨G,g,ng,_,loss,df⟩ := rows bin u z prim short'
  let e : Both (Fin n) (width n) ≃ Fin (n+width n) := finSumFinEquiv
  refine ⟨reindex e e G,fun i j => g _ _,by rw [det_reindex_self]; exact ng,?_,?_⟩
  · intro p
    have d := df p
    rw [defect,show Fintype.card (Both (Fin n) (width n)) = n+width n by simp [Both]] at d
    change n+width n ≤ (reindex e e (over (PF p) G)).rank + 240
    rw [rank_reindex]
    exact Nat.sub_le_iff_le_add'.mp d
  rw [det_reindex_self]
  rw [show H.det = B.det from start_det C] at loss
  have back : (M n:ℝ) ≤ 2 * exp (3*Flip.clock n) * (B.det:ℝ) := by
    rw [neg_mul,exp_neg] at ret
    have pos := exp_pos (3*Flip.clock n)
    field_simp at ret
    nlinarith
  have lg : (B.det:ℝ) ≤ (b:ℝ)^(width n) * G.det.natAbs := by
    have t := (Int.cast_le (R:=ℝ)).mpr ((le_abs_self B.det).trans loss)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_abs] at t
    rw [Int.cast_natAbs,Int.cast_abs]
    exact t
  have bnd := back.trans (mul_le_mul_of_nonneg_left lg (by positivity))
  rw [←mul_assoc] at bnd
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_pow]
  exact bnd.trans (mul_le_mul_of_nonneg_right power (Nat.cast_nonneg _))

theorem twelve (h : threshold ≤ n) :
    ∃ G : Square (n+width n), Binary G ∧ G.det ≠ 0 ∧
      (∀ p : Nat.Primes, n+width n ≤ (G.map (Int.castRingHom (ZMod p.val))).rank + 240) ∧
      M n ≤ n^exponent * G.det.natAbs :=
  from_rows (b:=2) h (by simpa only [Int.cast_ofNat] using polynomial (threshold_ge.trans h))
    (fun {_} => append_rows (regime h))

end
end BD.Fair
