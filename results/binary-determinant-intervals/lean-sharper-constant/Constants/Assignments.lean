import Constants.Parity

/-! Averaging over assignments to the common coordinates. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}

structure Near (P Q : Finset ℕ) : Prop where
  old : (P \ Q).card ≤ 1
  new : (Q \ P).card = 1

lemma Near.miss (h : Near P Q) : ¬Q ⊆ P := by
  intro t
  have := h.new
  rw [sdiff_eq_empty_iff_subset.mpr t,card_empty] at this
  contradiction

lemma Near.left (h : Near P Q) : (P \ (P ∩ Q)).card ≤ 1 := by
  simpa using h.old

lemma Near.right (h : Near P Q) : (Q \ (P ∩ Q)).card ≤ 1 := by
  simpa [inter_comm P] using h.new.le

lemma Near.count (h : Near P Q) :
    (↑(P ∩ Q).powerset.card:ℤ) = rate Q := by
  have e := card_sdiff_add_card_inter Q P
  rw [h.new,inter_comm Q] at e
  rw [card_powerset,show (P ∩ Q).card = Q.card-1 by omega,rate]
  push_cast; rfl

lemma size_part (b : U ⊆ P) (t : ¬U ⊆ Q) (h : (P \ Q).card ≤ 1) :
    ((P ∩ Q) ∩ U).card = U.card-1 := by
  have e : (P ∩ Q) ∩ U = U ∩ Q := by
    ext x; simp only [mem_inter]
    exact ⟨fun y => ⟨y.2,y.1.2⟩,fun y => ⟨⟨b y.1,y.2⟩,y.1⟩⟩
  have lo : 0 < (U \ Q).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr fun z => t (sdiff_eq_empty_iff_subset.mp z))
  have hi := (card_le_card (sdiff_subset_sdiff b (Subset.refl Q))).trans h
  have := card_sdiff_add_card_inter U Q
  rw [e];omega

lemma patch_total (F P U : Finset ℕ) :
    (∑ W ∈ F.powerset, adjust P W U) =
      if U ⊆ P then -freq U * (2:ℤ)^(F ∩ U).card else 0 := by
  by_cases a : U ⊆ P
  · simp only [adjust,a,true_and,↓reduceIte]
    rw [narrow (fun _ => -freq U),inter_comm U F,sum_const,card_powerset,nsmul_eq_mul]
    push_cast;ring
  simp [adjust,a]

lemma Near.total (h : Near P Q) (S : Fin n → Finset ℕ) :
    ∑ W ∈ (P ∩ Q).powerset, switch S P Q W =
      (rate Q-1) • observe S P + observe S Q := by
  ext i
  simp only [Finset.sum_apply]
  simp only [switch,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    h.count,patch_total,observe,parity]
  by_cases a : S i ⊆ P <;> by_cases b : S i ⊆ Q
  · simp only [a,b,↓reduceIte];ring
  · rw [size_part a b h.old]
    simp only [a,b,↓reduceIte,rate];ring
  · rw [inter_comm P Q,size_part b a h.new.le]
    simp only [a,b,↓reduceIte,rate];ring
  simp [a,b]

lemma height (P Q W U : Finset ℕ) :
    |parity P U + adjust Q W U - adjust P W U| ≤ rate U := by
  have f := abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp (freq_abs U)
  have g := rate_pos U
  rw [abs_le]
  by_cases a : U ⊆ P <;> by_cases b : U ⊆ Q <;> by_cases c : W ⊆ U <;>
    rcases f with t|t <;> simp [parity,adjust,a,b,c,t] <;> omega

lemma fee (P U : Finset ℕ) : |parity P U| ≤ rate U := by
  unfold parity
  split
  · rw [abs_mul,abs_neg,freq_abs,one_mul,abs_of_nonneg (by linarith [rate_pos U] : 0≤ rate U)]
  rw [abs_zero];linarith [rate_pos U]

lemma Near.diag (h : Near P Q) (a : W ⊆ P ∩ Q) :
    parity P Q + adjust Q W Q - adjust P W Q = -freq Q := by
  simp [parity,adjust,h.miss,a.trans inter_subset_right]

theorem Pack.play (pack : Pack S) {i : Fin n} (h : Near P (S i))
    (prev : ∀ j, S j ⊆ P → j < i) (cost : ∀ j, rate (S j) ≤ 2*(H:ℤ)) :
    Advances (sub S) H i (observe S (S i)) (observe S P) (rate (S i)) := by
  refine advance (rate_pos _) _ h.count (switch S P (S i)) ?_ ?_ (h.total S)
  · intro W hw
    have a := mem_powerset.mp hw
    refine ⟨?_,?_,fun j => (height P (S i) W (S j)).trans (cost j),
      pack.switched inter_subset_left inter_subset_right h.left h.right a⟩
    · change |parity P (S i) + adjust (S i) W (S i) - adjust P W (S i)| = 1
      rw [h.diag a,abs_neg,freq_abs]
    intro j lt
    have np : ¬ S j ⊆ P := fun e => lt.asymm (prev j e)
    have nq : ¬ S j ⊆ S i := fun e => lt.not_ge (pack.early _ _ e)
    simp [switch,observe,parity,adjust,np,nq]
  intro W hw
  change parity (S i) (S i) * (parity P (S i) + adjust (S i) W (S i) - adjust P W (S i)) = _
  rw [h.diag (mem_powerset.mp hw),parity,if_pos (Subset.refl _)]
  rcases abs_eq (by decide : (0:ℤ)≤1) |>.mp (freq_abs (S i)) with t|t <;> rw [t] <;> ring


end
end BD.Optim.Cube
