import Constants.Pulse

/-! A choice of binary row with positive contributions from three former
parities, using a local Walsh identity. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}

structure Quartet (P A B Y F : Finset ℕ) : Prop where
  mix : Y = (P ∆ A) ∆ B
  atP : F ⊆ P
  atA : F ⊆ A
  atB : F ⊆ B
  atY : F ⊆ Y
  two : (Y \ F).card = 2

def cross (S : Fin n → Finset ℕ) (P A B Y F W : Finset ℕ) :=
  rate Y • observe S P + (pulse S F W A + pulse S F W B -
    pulse S F W P - pulse S F W Y)

lemma Quartet.cost (h : Quartet P A B Y F) :
    2*(F.powerset.card:ℤ)=rate Y := by
  have g : Y.card = F.card+2 := by
    have e := card_sdiff_add_card_inter Y F
    rw [inter_eq_right.mpr h.atY,h.two] at e;omega
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,rate,g,show F.card+2-1=F.card+1 by omega,pow_succ']
  
lemma Quartet.eval (h : Quartet P A B Y F) (T : Finset ℕ) :
    chi Y T = chi P T * chi A T * chi B T := by rw [h.mix,chi_xor,chi_xor]

lemma Quartet.binary (h : Quartet P A B Y F) (pack : Pack S) (u : W ⊆ F) (j : Fin n) :
    ((cross S P A B Y F W) ᵥ* sub S) j = 0 ∨
    ((cross S P A B Y F W) ᵥ* sub S) j = rate Y := by
  have obs : 2*((observe S P) ᵥ* sub S) j = 1 - chi P (S j) := pack.par P j
  have eq : 2*((cross S P A B Y F W) ᵥ* sub S) j = rate Y * (1-chi P (S j)) +
      (chi P (S j)+chi Y (S j)-chi A (S j)-chi B (S j)) *
       (if F ∩ S j=W then (F.powerset.card:ℤ) else 0) := by
    rw [cross,add_vecMul,smul_vecMul,sub_vecMul,sub_vecMul,add_vecMul]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rw [mul_add,mul_left_comm,obs,mul_sub (2:ℤ),mul_sub (2:ℤ),mul_add (2:ℤ),
      pack.pulse_eval h.atA u,pack.pulse_eval h.atB u,
      pack.pulse_eval h.atP u,pack.pulse_eval h.atY u]
    ring
  rw [h.eval] at eq
  split_ifs at eq <;> rcases chi_sign P (S j) with a|a <;>
    rcases chi_sign A (S j) with b|b <;> rcases chi_sign B (S j) with c|c <;>
    rw [a,b,c] at eq <;> have := h.cost <;> omega

lemma sup_all (h : Quartet P A B Y F) (p : T ⊆ P) (a : T ⊆ A) (b : T ⊆ B) :
    T ⊆ Y := by
  intro i hi
  rw [h.mix,mem_symmDiff,mem_symmDiff]
  have := p hi
  have := a hi
  have := b hi
  tauto


end
end BD.Optim.Cube
