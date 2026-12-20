import Constants.RankPrice

/-! A binary border can simultaneously earn determinant growth and
satisfy a weighted reduction budget for all prime factors. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {U H : ℝ}

lemma choose_both (hr : 2*r.a < 1) (h : Fair F) (nz : A.det ≠ 0)
    (room : (∑ p ∈ divisors A.det, ticket C (earlier r F) p (defect A p)) < U)
    (hh : 0 < H) (mean : H ≤ 𝔼 w, peak A w) :
    ∃ (x : X → ℤ) (z : X ⊕ Unit → ℤ), (∀ i, Bit (x i)) ∧ (∀ i, Bit (z i)) ∧
      (1-2*r.a)*H*(U - ∑ p ∈ divisors A.det, ticket C (earlier r F) p (defect A p)) ≤
      |linearBorder A x z| *(U - ∑ p ∈ divisors A.det, outcome C A F x p z) := by
  let S := divisors A.det
  let T (p : Nat.Primes) := ticket C (earlier r F) p (defect A p)
  obtain ⟨w,hw⟩ := weighted_choice (flat (X → Bool)) (peak A) S (colPrice r C A F) T U
    (col_price_bound r C h nz)
  rw [flat_eq] at hw
  have cmp := (mul_le_mul_of_nonneg_right mean (sub_nonneg.mpr room.le)).trans hw
  have hx := payoff_positive (envelope_nonneg (peak_env A) w)
    ((mul_pos hh (sub_pos.mpr room)).trans_le cmp)
  let L := linearBorder A (vecBit w)
  let P (p : Nat.Primes) (z) := outcome C A F (vecBit w) p (attempt A w z)
  let μ := (coin r).iid (X ⊕ Unit)
  obtain ⟨z,hz⟩ := weighted_choice μ (rowVol L) S P (fun p => colPrice r C A F p w) U
    (fun p _ => row_price_bound hr C h A w p)
  refine ⟨vecBit w,attempt A w z,fun i => ?_,trial_bit (best_bits _) _,?_⟩
  · simp [vecBit,token,Bit]
  have av : (1-2*r.a)*peak A w ≤ μ.E (rowVol L) :=
    line_paid r L _ (best_bits L) (optimal L)
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr hr.le))
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right av (sub_nonneg.mpr hx.2.le)).trans hz

def volume (A : Matrix X X ℤ) := |(A.det:ℝ)|

lemma volume_pos (nz : A.det ≠ 0) : 0 < volume A := abs_pos.mpr (by exact_mod_cast nz)

lemma volume_nz (h : 0 < volume A) : A.det ≠ 0 := by
  intro e;simp [volume,e] at h

lemma binary_border (b : Binary A) {x : X → ℤ} {z : X ⊕ Unit → ℤ}
    (bx : ∀ i, Bit (x i)) (bz : ∀ i, Bit (z i)) :
    Binary (adjoin A (z ∘ Sum.inl) x (z (.inr ()))) := by
  rintro (i|i) (j|j)
  · exact b i j
  · exact bx i
  · exact bz (.inl j)
  exact bz (.inr ())

theorem paid_border (hr : 2*r.a < 1) (h : Fair F) (b : Binary A) (nz : A.det ≠ 0)
    (size : 99 ≤ Fintype.card X) (hn : Fintype.card X ≤ N)
    (hh : 0 < H) (mg : H ≤ growth (Fintype.card X))
    (ok : potential N C A (earlier r F) < U) :
    ∃ B : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ, Binary B ∧ B.det ≠ 0 ∧ potential N C B F < U ∧
      ((1-2*r.a)*H)*(volume A*(U-potential N C A (earlier r F))) ≤
        volume B*(U-potential N C B F) := by
  let S := divisors A.det
  let T (p : Nat.Primes) := ticket C (earlier r F) p (defect A p)
  have old : (∑ p ∈ S, T p) < U - uninsured N C A F := by
    exact lt_sub_iff_add_lt'.mpr ((add_le_add (uninsured_rise h b hn C r) le_rfl).trans_lt ok)
  have md := volume_pos nz
  have av := (mul_le_mul_of_nonneg_right mg md.le).trans (peak_mean b size)
  obtain ⟨x,z,bx,bz,hxz⟩ := choose_both hr h nz old (mul_pos hh md) av
  let B := adjoin A (z ∘ Sum.inl) x (z (.inr ()))
  rw [eval_border] at hxz
  have up : ((1-2*r.a)*H)*(volume A*(U-potential N C A (earlier r F))) ≤
      volume B*(U-potential N C B F) := by
    apply le_trans _ (le_trans hxz _)
    · rw [←mul_assoc,mul_assoc (1-2*r.a) H]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hr.le) (mul_pos hh md).le)
      unfold potential
      linarith only [uninsured_rise h b hn C r]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith only [next_price h nz N C x z]
  have pos := payoff_positive (show 0 ≤ volume B from abs_nonneg _)
    ((mul_pos (mul_pos (sub_pos.mpr hr) hh) (mul_pos md (sub_pos.mpr ok))).trans_le up)
  exact ⟨B,binary_border b bx bz,volume_nz pos.1,pos.2,up⟩

end
end BD.Optim.Amplify
