import Constants.Walsh

/-! A parity signal localized to a particular assignment. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}

def pulse (S : Fin n → Finset ℕ) (F W P : Finset ℕ) : Fin n → ℤ :=
  ∑ U ∈ F.powerset, chi U W • observe S (P \ U)

lemma pulse_total (S : Fin n → Finset ℕ) (F P : Finset ℕ) :
    ∑ W ∈ F.powerset, pulse S F W P = (F.powerset.card:ℤ) • observe S P := by
  unfold pulse;rw [sum_comm]
  have z : ∅ ∈ F.powerset := mem_powerset.mpr (empty_subset _)
  rw [sum_eq_single_of_mem ∅ z]
  · rw [←sum_smul,chi_avg (empty_subset _)]
    simp
  intro U hu ne
  rw [←sum_smul,chi_avg (mem_powerset.mp hu),if_neg ne,zero_smul]

lemma Pack.pulse_eval (pack : Pack S) (p : F ⊆ P) (h : W ⊆ F) (j : Fin n) :
    2*((pulse S F W P) ᵥ* sub S) j =
      signalSum F W-chi P (S j)*(if F ∩ S j=W then (F.powerset.card:ℤ) else 0) := by
  rw [←at_zero h,pulse,sum_vecMul,Finset.sum_apply,mul_sum,signalSum,signalSum,mul_sum,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro U u
  rw [smul_vecMul,Pi.smul_apply,smul_eq_mul,mul_left_comm,pack.par]
  change chi U W * (1-chi (P \ U) (S j)) = _
  rw [chi_del _ ((mem_powerset.mp u).trans p),chi_symm U (W ∆ S j),chi_xor,chi_symm W U,
    chi_symm (S j) U]
  ring

lemma pulse_coeff (S : Fin n → Finset ℕ) (F W P : Finset ℕ) (j : Fin n) :
    pulse S F W P j = signalSum (F \ S j) W * parity P (S j) := by
  unfold pulse signalSum
  rw [Finset.sum_apply,sum_mul]
  have e : (F \ S j).powerset ⊆ F.powerset := powerset_mono.mpr sdiff_subset
  have b (U : Finset ℕ) (u : U ∈ F.powerset) :
      S j ⊆ P \ U ↔ S j ⊆ P ∧ U ∈ (F \ S j).powerset := by
    simp only [mem_powerset] at *
    simp only [Finset.subset_iff,mem_sdiff] at *
    grind
  symm
  apply Eq.trans _ (sum_subset e (f:=fun U => (chi U W • observe S (P \ U)) j) ?_)
  · apply sum_congr rfl
    intro U u
    simp [observe,parity,b U (e u),u]
  intro U u no
  simp [observe,parity,b U u,no]


end
end BD.Optim.Cube
