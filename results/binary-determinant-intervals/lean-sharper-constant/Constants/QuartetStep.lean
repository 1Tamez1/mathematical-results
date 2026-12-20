import Constants.QuartetLine

/-! Average over assignments and retain all three earlier responses. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}

lemma above {F : Finset ℕ} (f : Finset ℕ → ℤ) {t : ℤ}
    (eq : ∑ W ∈ F.powerset, f W = F.powerset.card*t) :
    ∃ W ∈ F.powerset, t ≤ f W := by
  by_contra! h
  have v := sum_lt_sum_of_nonempty (show F.powerset.Nonempty from
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩) h
  rw [eq,sum_const,nsmul_eq_mul] at v
  exact lt_irrefl _ v

theorem Quartet.step (h : Quartet P A B (S i) F) (pack : Pack S)
    (p : Behind S i P) (a : Behind S i A) (b : Behind S i B)
    (cost : ∀ j, rate (S j) ≤ 2*(H:ℤ)) (z : Fin n → ℤ) :
    ∃ (r : Fin n → ℤ) (c : ℤ), Line (sub S) H i r ∧
      |r ⬝ᵥ (z+Pi.single i c)| ≤ 1 ∧
      rate (S i)+(rate (S i)-1)*(observe S P ⬝ᵥ z)+
        (observe S A ⬝ᵥ z)+(observe S B ⬝ᵥ z) ≤ observe S (S i) ⬝ᵥ (z+Pi.single i c) := by
  let f (W : Finset ℕ) := cross S P A B (S i) F W ⬝ᵥ z
  have eq : ∑ W ∈ F.powerset, f W = F.powerset.card *
      ((rate (S i)-1)*(observe S P ⬝ᵥ z)+(observe S A ⬝ᵥ z)+
      (observe S B ⬝ᵥ z)-(observe S (S i) ⬝ᵥ z)) := by
    unfold f
    rw [←sum_dotProduct,cross_total,smul_dotProduct,sub_dotProduct,add_dotProduct,add_dotProduct,
      smul_dotProduct,smul_eq_mul,smul_eq_mul]
  obtain ⟨W,w,lo⟩ := above f eq
  obtain ⟨r,l,e,d⟩ := h.line pack p a b cost (mem_powerset.mp w)
  have fval : f W = rate (S i)*(r ⬝ᵥ z) := by
    unfold f;rw [←e,smul_dotProduct,smul_eq_mul]
  have sq : r i * r i = 1 := by rw [←sq,←sq_abs,l.diag];norm_num
  have piv : observe S (S i) i * r i = -rate (S i) := by
    change parity (S i) (S i) * r i = _
    rw [parity,if_pos (Subset.refl _),←d,mul_right_comm,neg_mul,sq]
    ring
  refine ⟨r,r i*(-1-r ⬝ᵥ z),l,?_,?_⟩
  · rw [dotProduct_add,dotProduct_single,←mul_assoc,sq,one_mul,add_sub_cancel,abs_neg,abs_one]
  rw [dotProduct_add,dotProduct_single,←mul_assoc,piv]
  linarith only [lo,fval]

lemma singleton_step (pack : Pack S) (one : rate (S i) = 1)
    (cost : ∀ j, rate (S j) ≤ 2*(H:ℤ)) (z : Fin n → ℤ) :
    ∃ (r : Fin n → ℤ) (c : ℤ), Line (sub S) H i r ∧
      |r ⬝ᵥ (z+Pi.single i c)| ≤ 1 ∧ 1 ≤ observe S (S i) ⬝ᵥ (z+Pi.single i c) := by
  let r := observe S (S i)
  have d : |r i|=1 := by simp [r,observe,parity,one,freq_abs]
  have l : Line (sub S) H i r := by
    refine ⟨d,fun j g => ?_,fun j => (fee _ _).trans (cost j),pack.par_bits _⟩
    exact if_neg (fun s => g.not_ge (pack.early _ _ s))
  have eq : r ⬝ᵥ (z+Pi.single i (r i*(1-r ⬝ᵥ z))) = 1 := by
    have q : r i*r i = 1 := by rw [←sq,←sq_abs,d];norm_num
    rw [dotProduct_add,dotProduct_single,←mul_assoc,q,one_mul,add_sub_cancel]
  exact ⟨r,_,l,by rw [eq,abs_one],eq.ge⟩


end
end BD.Optim.Cube
