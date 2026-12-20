import Constants.QuartetHeight

/-! A genuinely binary triangular line, recovered over the integers. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}

lemma unscale {c : Fin n → ℤ} {q : ℤ} (pack : Pack S) (p : 0 < q)
    (b : ∀ j, (c ᵥ* sub S) j = 0 ∨ (c ᵥ* sub S) j = q) :
    ∃ r : Fin n → ℤ, q • r = c ∧ ∀ j, Bit ((r ᵥ* sub S) j) := by
  let f (j : Fin n) : ℤ := if (c ᵥ* sub S) j = 0 then 0 else 1
  have e : q • f = c ᵥ* sub S := by
    ext j
    rcases b j with h|h <;> simp [f,h,p.ne']
  have u : IsUnit (sub S).det := by rw [pack.det];exact isUnit_one
  refine ⟨f ᵥ* (sub S)⁻¹,?_,?_⟩
  · rw [←smul_vecMul,e,vecMul_vecMul,mul_nonsing_inv _ u,vecMul_one]
  rw [vecMul_vecMul,nonsing_inv_mul _ u,vecMul_one]
  intro j
  unfold f Bit;split <;> simp

lemma Quartet.line (h : Quartet P A B (S i) F) (pack : Pack S)
    (p : Behind S i P) (a : Behind S i A) (b : Behind S i B)
    (cost : ∀ j, rate (S j) ≤ 2*(H:ℤ)) (u : W ⊆ F) :
    ∃ r, Line (sub S) H i r ∧ rate (S i) • r = cross S P A B (S i) F W ∧
      r i = freq (S i) := by
  have rp : 0 < rate (S i) := by linarith [rate_pos (S i)]
  obtain ⟨r,e,br⟩ := unscale pack rp (h.binary pack u)
  have f : r i = freq (S i) := by
    apply mul_left_cancel₀ rp.ne'
    change (rate (S i) • r) i = _
    rw [e,diag_cross h p a b,mul_comm]
  refine ⟨r,⟨by rw [f,freq_abs],?_,?_,br⟩,e,f⟩
  · intro j l
    apply mul_left_cancel₀ rp.ne'
    change (rate (S i) • r) j = _
    rw [e,tail_cross pack p a b F W j l,mul_zero]
  intro j
  apply le_trans _ (cost j)
  have z := height_cross h S W j
  rw [←e,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos rp] at z
  exact le_of_mul_le_mul_left z rp

lemma cross_total (P A B Y F : Finset ℕ) (S : Fin n → Finset ℕ) :
    ∑ W ∈ F.powerset, cross S P A B Y F W =
    (F.powerset.card:ℤ) • ((rate Y-1) • observe S P + observe S A +
      observe S B - observe S Y) := by
  unfold cross
  rw [sum_add_distrib,sum_const] 
  simp only [sum_sub_distrib,sum_add_distrib,pulse_total]
  ext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.natCast_apply,nsmul_eq_mul,smul_eq_mul]
  ring


end
end BD.Optim.Cube
