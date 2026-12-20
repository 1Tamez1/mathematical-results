import Constants.Mask

/-! The exact binary row values, including the arbitrary chosen assignment. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}

lemma narrow (f : Finset ℕ → ℤ) (P T : Finset ℕ) :
    (∑ U ∈ T.powerset, if U ⊆ P then f U else 0) = ∑ U ∈ (P ∩ T).powerset, f U := by
  have e : T.powerset.filter (· ⊆ P) = (P ∩ T).powerset := by
    ext U; simp [subset_inter_iff,and_comm]
  rw [←sum_filter,e]

def observe (S : Fin n → Finset ℕ) (P : Finset ℕ) := parity P ∘ S

lemma Pack.par (h : Pack S) (P : Finset ℕ) (j : Fin n) :
    2 * ((observe S P) ᵥ* sub S) j = 1 - freq (P ∩ S j) := by
  let f (U : Finset ℕ) := if U ⊆ P then -(-2:ℤ)^U.card else 0
  have e : f ∘ S = (2:ℤ) • observe S P := by
    ext i
    by_cases v : S i ⊆ P
    · simpa [f,observe,parity,v] using (weight (h.pos i)).symm
    simp [f,observe,parity,v]
  have z : f ∅ = -1 := by simp [f]
  have t := h.evaluate f j
  rw [e,z,smul_vecMul,Pi.smul_apply,smul_eq_mul] at t
  change _ = ∑ U ∈ (S j).powerset, if U ⊆ P then -(-2:ℤ)^U.card else 0 at t
  rw [narrow (fun U => -(-2:ℤ)^U.card),sum_neg_distrib,total_freq] at t
  linarith

lemma bit_of_freq {a : ℤ} (e : 2*a=1-freq P) : Bit a := by
  rcases abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp (freq_abs P) with u|u <;> unfold Bit <;> omega

lemma Pack.par_bits (h : Pack S) (P : Finset ℕ) (j : Fin n) :
    Bit ((observe S P ᵥ* sub S) j) := bit_of_freq (h.par P j)

lemma Pack.patch (h : Pack S) (P W : Finset ℕ) (j : Fin n) :
    ((adjust P W ∘ S) ᵥ* sub S) j =
      (if W=∅ then 1 else 0) - (if P ∩ S j=W then freq W else 0) := by
  have t := h.evaluate (adjust P W) j
  have e : adjust P W ∅ = -(if W=∅ then 1 else 0) := by
    by_cases a : W=∅ <;> simp [adjust,freq,a]
  have u (U : Finset ℕ) : adjust P W U =
      if U ⊆ P then -(if W ⊆ U then freq U else 0) else 0 := by
    unfold adjust;split_ifs <;> simp_all only [neg_zero] <;> tauto
  rw [e,sum_congr rfl (fun U _ => u U),
    narrow (fun U => -(if W ⊆ U then freq U else 0)),sum_neg_distrib,cancel] at t
  linarith

variable {F : Finset ℕ}

lemma stays (a : W ⊆ F) (b : F ⊆ P) (e : P ∩ T = W) : F ∩ T = W := by
  rw [←e] at a
  exact Subset.antisymm ((inter_subset_inter b (Subset.refl T)).trans e.le)
    (e.ge.trans (subset_inter a inter_subset_right))

lemma change_sign (b : F ⊆ P) (thin : (P \ F).card ≤ 1) (e : F ∩ T = W) :
    freq (P ∩ T)-2*(if P ∩ T=W then freq W else 0) = -freq W := by
  by_cases eq : P ∩ T = W
  · rw [if_pos eq,eq];ring
  have sub : W ⊆ P ∩ T := e.ge.trans (inter_subset_inter b (Subset.refl _))
  have gap := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm eq⟩)
  have ss : (P ∩ T) \ W ⊆ P \ F := by
    intro i hi
    obtain ⟨h,m⟩ := mem_sdiff.mp hi
    rw [←e] at m
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun v => m (mem_inter.mpr ⟨v,(mem_inter.mp h).2⟩)⟩
  have t := (card_le_card ss).trans thin
  rw [card_sdiff_of_subset sub] at t
  rw [if_neg eq,show freq (P ∩ T) = -freq W by
    simp [freq,show (P ∩ T).card = W.card+1 by omega,pow_succ]]
  ring

def switch (S : Fin n → Finset ℕ) (P Q W : Finset ℕ) : Fin n → ℤ :=
  observe S P + (adjust Q W ∘ S) - (adjust P W ∘ S)

lemma Pack.switched (h : Pack S) (p : F ⊆ P) (q : F ⊆ Q)
    (u : (P \ F).card ≤ 1) (v : (Q \ F).card ≤ 1) (a : W ⊆ F) (j : Fin n) :
    Bit ((switch S P Q W ᵥ* sub S) j) := by
  rw [switch,sub_vecMul,add_vecMul,Pi.sub_apply,Pi.add_apply,h.patch,h.patch]
  by_cases e : F ∩ S j = W
  · apply bit_of_freq (P:=Q ∩ S j)
    linarith only [h.par P j,change_sign p u e,change_sign q v e]
  have np : P ∩ S j ≠ W := fun z => e (stays a p z)
  have nq : Q ∩ S j ≠ W := fun z => e (stays a q z)
  rw [if_neg np,if_neg nq,add_sub_cancel_right]
  exact h.par_bits P j


end
end BD.Optim.Cube
