import Presentation.Cofactor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Binary functions with any admissible top coefficient under the
integer Möbius transformation on subsets. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {K : Type} [DecidableEq K] {S T : Finset K}

def parity (T U : Finset K) : ℤ := (-1)^(T.card+U.card)
def coeff (T : Finset K) (f : Finset K → ℤ) := ∑ U ∈ T.powerset, parity T U * f U

def monomial (S U : Finset K) : ℤ := if S ⊆ U then 1 else 0

omit [DecidableEq K] in
lemma sign (T U : Finset K) : parity T U = 1 ∨ parity T U = -1 := by
  unfold parity
  generalize T.card+U.card=n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h|h <;> simp [h]

omit [DecidableEq K] in
@[simp] lemma self_sign (T : Finset K) : parity T T = 1 := by
  rw [parity,←two_mul,pow_mul]
  norm_num

lemma cancel_outside (h : ¬T ⊆ S) (f : Finset K → ℤ) :
    coeff T (fun U => f (U ∩ S)) = 0 := by
  obtain ⟨i,hi,out⟩ := not_subset.mp h
  let R := T.erase i
  have eq : insert i R = T := insert_erase hi
  have ne : i ∉ R := notMem_erase i T
  rw [coeff,←eq,sum_powerset_insert ne,←sum_add_distrib]
  apply sum_eq_zero
  intro U hu
  have n : i ∉ U := fun e => ne (mem_powerset.mp hu e)
  rw [insert_inter_of_notMem out,parity,parity,card_insert_of_notMem n,←add_assoc,pow_succ]
  ring

lemma monomial_coeff (T S : Finset K) :
    coeff T (monomial S) = if S = T then 1 else 0 := by
  by_cases eq : S = T
  · subst S
    rw [if_pos rfl,coeff,sum_eq_single_of_mem T (mem_powerset.mpr (Subset.refl T))]
    · simp [monomial]
    intro U hu ne
    have no : ¬T ⊆ U := fun l => ne (Subset.antisymm (mem_powerset.mp hu) l)
    simp [monomial,no]
  rw [if_neg eq]
  by_cases le : T ⊆ S
  · have nt : ¬S ⊆ T := fun e => eq (Subset.antisymm e le)
    apply sum_eq_zero
    intro U hu
    have no : ¬S ⊆ U := fun l => nt (Subset.trans l (mem_powerset.mp hu))
    simp [monomial,no]
  have e : monomial S = (fun U => monomial S (U ∩ S)) := by
    funext U
    simp [monomial,subset_inter_iff]
  rw [e]
  exact cancel_outside le (monomial S)

lemma balanced (h : S.Nonempty) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    (S.powerset.filter fun U => parity S U = z).card = 2^(S.card-1) := by
  have ns : ¬S ⊆ ∅ := by obtain ⟨i,hi⟩ := h; exact fun e => notMem_empty _ (e hi)
  have zero := cancel_outside ns (fun _ => (1:ℤ))
  simp only [coeff,mul_one] at zero
  let P := fun U => parity S U = z
  have pair (U : Finset K) : z * parity S U =
      (if P U then (1:ℤ) else 0) - (if ¬P U then 1 else 0) := by
    rcases hz with hz|hz <;> rcases sign S U with e|e <;> norm_num [P,hz,e]
  have e : ∑ U ∈ S.powerset, z * parity S U = 0 := by rw [←mul_sum,zero,mul_zero]
  simp_rw [pair] at e
  rw [sum_sub_distrib,sum_boole,sum_boole] at e
  have sum := filter_card_add_filter_neg_card_eq_card (s:=S.powerset) P
  rw [card_powerset,show 2^S.card = 2^(S.card-1)*2 by
    rw [←pow_succ,Nat.sub_add_cancel (card_pos.mpr h)]] at sum
  have same : (S.powerset.filter P).card = (S.powerset.filter (fun U => ¬P U)).card := by
    exact Int.ofNat_inj.mp (sub_eq_zero.mp e)
  rw [← same] at sum
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by rwa [mul_two])

lemma choose_value (h : S.Nonempty) (a : ℤ) (ha : |a| ≤ (2:ℤ)^(S.card-1)) :
    ∃ f : Finset K → ℤ, (∀ U, Bit (f U)) ∧ (a=0 → ∀ U, f U = 0) ∧
      coeff S f = a ∧ ∀ T, ¬T ⊆ S → coeff T f = 0 := by
  let z : ℤ := if 0 ≤ a then 1 else -1
  have sg : z = 1 ∨ z = -1 := by unfold z; split <;> simp
  have l : a.natAbs ≤ (S.powerset.filter fun U => parity S U = z).card := by
    rw [balanced h z sg,← Int.ofNat_le,Int.natCast_natAbs]
    exact_mod_cast ha
  obtain ⟨J,sub,sz⟩ := exists_subset_card_eq l
  let g (U : Finset K) : ℤ := if U ∈ J then 1 else 0
  let f := fun U => g (U ∩ S)
  refine ⟨f,fun U => ?_,?_,?_,fun T e => cancel_outside e g⟩
  · unfold f g; split
    · exact one_bit
    exact zero_bit
  · intro e U
    have empty : J = ∅ := card_eq_zero.mp (by rw [sz,e]; rfl)
    simp [f,g,empty]
  have inc : J ⊆ S.powerset := sub.trans (filter_subset _ _)
  have form : ∀ U ∈ S.powerset, parity S U * f U = if U ∈ J then z else 0 := by
    intro U hU
    unfold f g
    rw [inter_eq_left.mpr (mem_powerset.mp hU)]
    by_cases q : U ∈ J
    · rw [if_pos q,if_pos q,mul_one]
      exact (mem_filter.mp (sub q)).2
    rw [if_neg q,if_neg q,mul_zero]
  rw [coeff,sum_congr rfl form,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr inc,
    sum_const,nsmul_eq_mul,sz,Int.natCast_natAbs]
  unfold z
  split
  next v => rw [abs_of_nonneg v,mul_one]
  next v => rw [abs_of_neg (not_le.mp v),neg_mul_neg,mul_one]

end
end BD.Cube
