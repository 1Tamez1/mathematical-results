import Constants.CubeCheck

/-! Walsh averaging on the common coordinates of a quartet. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}

def chi (A B : Finset ℕ) := freq (A ∩ B)

lemma chi_sign (A B : Finset ℕ) : chi A B = 1 ∨ chi A B = -1 :=
  (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (freq_abs _)

lemma chi_symm (A B : Finset ℕ) : chi A B = chi B A := by
  rw [chi,inter_comm];rfl

lemma chi_ins {a : ℕ} (aU : a ∉ U) :
    chi (insert a U) B = (if a ∈ B then (-1:ℤ) else 1)*chi U B := by
  by_cases b : a ∈ B
  · have e : insert a U ∩ B = insert a (U ∩ B) := by
      ext i
      simp only [mem_inter,mem_insert];grind
    simp [chi,freq,e,b,card_insert_of_notMem (by simp [aU] : a∉U∩B),pow_succ]
  have e : insert a U ∩ B = U ∩ B := by ext i;simp only [mem_inter,mem_insert];grind
  simp [chi,e,b]

lemma chi_xor (T A B : Finset ℕ) : chi (A ∆ B) T = chi A T * chi B T := by
  rw [chi_symm,chi_symm A,chi_symm B]
  induction T using Finset.induction_on with
  | empty => simp [chi,freq]
  | @insert a T h ih =>
    rw [chi_ins h,chi_ins h,chi_ins h,ih]
    by_cases b : a ∈ B <;> by_cases q : a ∈ A <;>
      simp [mem_symmDiff,b,q]

lemma chi_del (T : Finset ℕ) (u : U ⊆ P) : chi (P \ U) T = chi P T * chi U T := by
  rw [←chi_xor,show P ∆ U = P \ U by ext i;simp only [mem_symmDiff,mem_sdiff];grind]

def signalSum (F W : Finset ℕ) := ∑ U ∈ F.powerset, chi U W

lemma chi_sum (F W : Finset ℕ) :
    signalSum F W = if F ∩ W = ∅ then (F.powerset.card:ℤ) else 0 := by
  induction F using Finset.induction_on with
  | empty => simp [signalSum,chi,freq]
  | @insert a F h ih =>
    unfold signalSum at *
    rw [sum_powerset_insert h]
    have e : ∑ U ∈ F.powerset, chi (insert a U) W =
        (if a ∈ W then (-1:ℤ) else 1)*∑ U ∈ F.powerset, chi U W := by
      rw [mul_sum]
      exact sum_congr rfl fun U u => chi_ins (fun t => h (mem_powerset.mp u t))
    rw [e,ih]
    by_cases b : a ∈ W
    · have u : insert a F ∩ W ≠ ∅ :=
        nonempty_iff_ne_empty.mp ⟨a,mem_inter.mpr ⟨mem_insert_self _ _,b⟩⟩
      simp only [if_neg u,if_pos b,neg_one_mul,add_neg_cancel]
    have u : insert a F ∩ W = F ∩ W := by ext i;simp only [mem_inter,mem_insert];grind
    simp only [b,ite_false,u,card_powerset,card_insert_of_notMem h,pow_succ]
    push_cast;split <;> ring

lemma chi_avg (u : U ⊆ F) :
    ∑ W ∈ F.powerset, chi U W = if U = ∅ then (F.powerset.card:ℤ) else 0 := by
  rw [sum_congr rfl (fun W (_ : W ∈ F.powerset) => chi_symm U W)]
  simpa only [inter_eq_right.mpr u] using chi_sum F U

lemma at_zero (h : W ⊆ F) (T : Finset ℕ) :
    signalSum F (W ∆ T) = if F ∩ T=W then (F.powerset.card:ℤ) else 0 := by
  have e : F ∩ (W ∆ T) = ∅ ↔ F ∩ T = W := by
    simp only [Finset.ext_iff,mem_inter,mem_symmDiff,notMem_empty]
    grind
  simp only [chi_sum,e]


end
end BD.Optim.Cube
