import Proof.SignedTransfer
import Proof.Interval

/-! The surplus in the uniform order bound allows negative targets too. -/
namespace BD
open Real Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {n : ℕ} {D : ℤ}

lemma Entry.negSucc (r : Entry n D) : Entry (n+1) (-D) := by
  obtain ⟨A,s,j,b,v,h,_⟩ := r
  let L : Matrix Unit (Fin n) ℤ := of (fun _ => pick j)
  let U := fromBlocks A 0 L (1 : Matrix Unit Unit ℤ)
  have act : A *ᵥ ((A⁻¹).col s) = pick s := by
    rw [← mulVec_single_one,mulVec_mulVec,A.mul_nonsing_inv (by rw [v]; exact isUnit_one),
      one_mulVec]
    rfl
  have act' : L *ᵥ ((A⁻¹).col s) + (fun _ : Unit => -D) = 0 := by
    ext i
    change pick j ⬝ᵥ (A⁻¹).col s + -D = 0
    simp [pick,h]
  have c : Witness U (Sum.inl s) (Sum.inr ()) (-D) := by
    apply inverse_witness (w:=Sum.elim ((A⁻¹).col s) (fun _ => -D))
    · exact binary_blocks b binary_zero (fun _ i => bit_pick _ i) binary_one
    · unfold U; rw [det_fromBlocks_zero₁₂,v,det_one,mul_one]
    · unfold U
      rw [blocks_action,act,zero_mulVec,add_zero,one_mulVec,act',pick_left]
    rfl
  exact entry_of_witness c (by simp)

theorem signed_interval (h : 2 ≤ n) (hd : |D| ≤ (M n:ℤ)) :
    Entry (n + added transferConstant n) D := by
  by_cases lo : 0 ≤ D
  · exact interval_integer h lo ((le_abs_self D).trans hd)
  rw [abs_of_neg (by omega : D < 0)] at hd
  have hp : (-D).toNat ≤ M n := by omega
  suffices q : ∃ t, Realized t (-D).toNat ∧ t+1 ≤ n + added transferConstant n by
    obtain ⟨t,r,u⟩ := q
    have e := (realized_iff.mp r).negSucc.pad u
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ -D),neg_neg] at e
  rcases le_total cutoff n with hlarge|hsmall
  · refine ⟨_,interval_large hlarge hp,?_⟩
    rw [add_assoc]
    apply Nat.add_le_add_left
    rw [← Nat.cast_le (α:=ℝ),added,added]
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    have z := log_lower h
    have u := Nat.ceil_lt_add_one (show 0 ≤ 40000000000*log (n:ℝ) by linarith)
    unfold transferConstant
    linarith
  have q := scale_at (n:=cutoff) le_rfl
  refine ⟨_,scaled_targets q (hp.trans (M_mono hsmall)),?_⟩
  have floor : 2*cutoff ≤ added transferConstant n := by
    rw [← Nat.cast_le (α:=ℝ),added]
    apply le_trans _ (Nat.le_ceil _)
    norm_num [cutoff,transferConstant]
    linarith [log_lower h]
  have := q.large
  omega

end
end BD
