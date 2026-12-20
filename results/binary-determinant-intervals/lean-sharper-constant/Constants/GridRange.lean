import Constants.Grid

/-! A signed subset-sum interval from the doubling circuit. -/
namespace BD.Optim.Grid
open Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

def weights (n : ℕ) (i : Fin n) : ℤ := 2^i.val

lemma total (n : ℕ) : ∑ i, weights n i = 2^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i, weights n i)+(2:ℤ)^n = _
    rw [ih,pow_succ];ring

lemma positive {t : ℤ} (p : 0 ≤ t) (h : t < 2^n) :
    Presentation.DetRange.Covers (weights n) t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at h
    exact ⟨0,fun _ => zero_bit,by simp;omega⟩
  | succ n ih =>
    rw [pow_succ] at h
    let d : ℤ := if t < 2^n then 0 else 1
    have e : Bit d ∧ 0 ≤ t-d*2^n ∧ t-d*2^n < 2^n := by
      unfold d;split
      · exact ⟨zero_bit,by rw [zero_mul,sub_zero];omega⟩
      exact ⟨one_bit,by rw [one_mul];omega⟩
    obtain ⟨w,b,u⟩ := ih e.2.1 e.2.2
    refine ⟨Fin.snoc (α:=fun _ => ℤ) w d,?_,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last];exact e.1
      | cast i => rw [Fin.snoc_castSucc];exact b i
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    change (∑ i, w i * weights n i)+d*2^n = _
    rw [u,sub_add_cancel]

lemma doubles (n : ℕ) :
    (1-carry (fun _ : Fin n => 2)) *ᵥ weights (n+1) = pick 0 := by
  rw [sub_mulVec,one_mulVec]
  ext i
  induction i using Fin.cases with
  | zero => simp [weights,mulVec,dotProduct,first,pick]
  | succ i =>
    simp [weights,mulVec,dotProduct,later,pow_succ',pick]

namespace Pairs
variable (F : Pairs n Y Z)
def combined := Sum.elim (-(F.Inc *ᵥ weights (n+1))) (weights (n+1))
def matrix := fromBlocks 1 F.Inc F.Take F.Tail

lemma side : (∑ i : Y, F.combined (Sum.inl (Sum.inl i))) = -((2:ℤ)^(n+1)-1) := by
  simp only [combined,Sum.elim_inl,Pi.neg_apply,mulVec,dotProduct,sum_neg_distrib]
  rw [sum_comm]
  simp [Inc,pick,Pi.single_apply,total]

include F in
lemma range : RangeAt ((Y ⊕ Z) ⊕ Fin (n+1)) (-(2^(n+1)-1)) (2^(n+1)-1) := by
  refine ⟨F.matrix,F.combined,Sum.inr 0,
    binary_blocks binary_one F.inc_bit F.take_bit F.tail_bits,?_,?_,?_⟩
  · rw [matrix,det_fromBlocks_one₁₁,Tail,add_sub_cancel_right,triangular]
  · unfold matrix combined
    rw [blocks_action,one_mulVec,neg_add_cancel,mulVec_neg,mulVec_mulVec,neg_add_eq_sub,pick_right,
      ←sub_mulVec,Tail,add_sub_cancel_right,doubles]
  intro t l r
  let d : ℤ := if t < 0 then 1 else 0
  have dk : Bit d ∧ 0 ≤ t+d*(2^(n+1)-1) ∧ t+d*(2^(n+1)-1) < 2^(n+1) := by
    unfold d;split
    · exact ⟨one_bit,by rw [one_mul];omega⟩
    exact ⟨zero_bit,by rw [zero_mul,add_zero];omega⟩
  obtain ⟨w,b,u⟩ := positive dk.2.1 dk.2.2
  refine ⟨Sum.elim (Sum.elim (fun _ => d) (fun _ => 0)) w,?_,?_⟩
  · rintro ((i|i)|i)
    · exact dk.1
    · exact zero_bit
    exact b _
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,
    ←mul_sum,F.side]
  change d * -(2^(n+1)-1) + (∑ i, w i * weights (n+1) i) = t
  rw [u];ring
end Pairs

theorem grid_range (h : 2 ≤ m) (size : n+1 ≤ m*(m+1)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y),
      Fintype.card Y = n+1+2*m+1 ∧ RangeAt Y (-(2^(n+1)-1)) (2^(n+1)-1) :=
  ⟨(Fin m ⊕ Fin (m+1)) ⊕ Fin (n+1),inferInstance,inferInstance,by simp;omega,(consecutive h size).range⟩

theorem grid_codec {H : ℕ} (h : 2 ≤ m) (size : n+1 ≤ m*(m+1)) (cost : H < 2^(n+1)) :
    Codec H (n+1+2*m+1) := by
  obtain ⟨Y,f,d,sz,r⟩ := grid_range h size
  have cc : (H:ℤ)<2^(n+1) := by exact_mod_cast cost
  exact codec_from_range r (by omega) (by omega) (by omega) (by omega) sz

end
end BD.Optim.Grid
