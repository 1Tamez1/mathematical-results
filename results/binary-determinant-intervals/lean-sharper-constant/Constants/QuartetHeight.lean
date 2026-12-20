import Constants.Quartet

/-! No coefficient exceeds the original parity height. The diagonal
coefficient is minus that of the new parity divided by its rate. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}

lemma charge (h : Quartet P A B Y F) (W T : Finset ℕ) :
    0 ≤ signalSum (F \ T) W ∧ 2*signalSum (F \ T) W ≤ rate Y := by
  have v : ((F \ T).powerset.card:ℤ) ≤ F.powerset.card := by
    exact_mod_cast card_le_card (powerset_mono.mpr sdiff_subset)
  rw [chi_sum]
  have z := h.cost
  have u := rate_pos Y
  split_ifs <;> omega

def keep (T P : Finset ℕ) : ℤ := if T ⊆ P then 1 else 0

lemma factor (P T : Finset ℕ) : parity P T = -freq T * rate T * keep T P := by
  by_cases a : T ⊆ P <;> simp [keep,parity,a]

lemma magnitude (h : Quartet P A B Y F) (W T : Finset ℕ) :
    |rate Y * keep T P + signalSum (F \ T) W *
      (keep T A + keep T B - keep T P - keep T Y)| ≤ rate Y := by
  have ⟨l,r⟩ := charge h W T
  have t := sup_all (T:=T) h
  have p := rate_pos Y
  rw [abs_le]
  unfold keep
  split_ifs <;> simp only [mul_add,mul_sub,mul_one,mul_zero] <;> first | omega | tauto
  
theorem height_cross (h : Quartet P A B Y F) (S : Fin n → Finset ℕ) (W : Finset ℕ) (j : Fin n) :
    |cross S P A B Y F W j| ≤ rate Y * rate (S j) := by
  have u := magnitude h W (S j)
  have e : cross S P A B Y F W j =
      (rate Y * keep (S j) P + signalSum (F \ S j) W *
        (keep (S j) A + keep (S j) B - keep (S j) P - keep (S j) Y)) * (-freq (S j)*rate (S j)) := by
    simp only [cross,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,observe,
      Function.comp_apply,pulse_coeff,factor]
    ring
  have p : 0 ≤ rate (S j) := by linarith [rate_pos (S j)]
  rw [e,abs_mul,abs_mul,abs_neg,freq_abs,one_mul,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_right u p

def Behind (S : Fin n → Finset ℕ) (i : Fin n) (P : Finset ℕ) :=
  ∀ j, S j ⊆ P → j < i

lemma Behind.zero (p : Behind S i P) (l : i≤j) : parity P (S j) = 0 :=
  if_neg (fun s => l.not_gt (p j s))

lemma tail_cross (pack : Pack S) (p : Behind S i P) (a : Behind S i A)
    (b : Behind S i B) (F W : Finset ℕ) (j : Fin n) (l : i < j) :
    cross S P A B (S i) F W j = 0 := by
  have z : parity (S i) (S j) = 0 := if_neg (fun v => l.not_ge (pack.early _ _ v))
  simp only [cross,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,observe,
    Function.comp_apply,pulse_coeff,p.zero l.le,a.zero l.le,b.zero l.le,z]
  ring

lemma diag_cross (h : Quartet P A B (S i) F)
    (p : Behind S i P) (a : Behind S i A) (b : Behind S i B) (W : Finset ℕ) :
    cross S P A B (S i) F W i = freq (S i)*rate (S i) := by
  have z : signalSum (F \ S i) W = 1 := by
    simp [signalSum,sdiff_eq_empty_iff_subset.mpr h.atY,chi,freq]
  simp only [cross,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,observe,
    Function.comp_apply,pulse_coeff,p.zero le_rfl,a.zero le_rfl,b.zero le_rfl,z]
  simp [parity]


end
end BD.Optim.Cube
