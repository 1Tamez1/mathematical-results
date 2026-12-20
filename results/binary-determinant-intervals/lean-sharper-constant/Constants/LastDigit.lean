import Constants.LongPair
import Constants.Projected

/-! Only the second corner needs a long alphabet. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {T : ℕ} [NeZero T]

variable (A : Matrix X X ℤ) (C : Matrix X Bool ℤ) (x : X → ℤ)

lemma tiny_arm (h : 32 ≤ T) (w : Bool → Fin T) :
    pr (fun i : Fin 32 => |sampleMinor A C x true (Function.update w true (i.castLE h))| < |A.det|) ≤ 2/(↑(32:ℕ):ℝ) := by
  let f (a : Fin 32) := sampleMinor A C x true (Function.update w true (a.castLE h))
  have bd (a b : Fin 32) (ne : a ≠ b) : |A.det| ≤ |f a - f b| := by
    have l : (1:ℤ) ≤ |(a.val:ℤ) - b.val| := by
      have e : a.val ≠ b.val := fun e => ne (Fin.ext e)
      have := abs_pos.mpr (sub_ne_zero.mpr (show (a.val:ℤ) ≠ b.val by exact_mod_cast e))
      omega
    unfold f
    rw [corner_slope,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) l
  let P (a : Fin 32) := 0 ≤ f a ∧ f a < |A.det|
  let Q (a : Fin 32) := f a < 0 ∧ -f a < |A.det|
  have u : pr P ≤ 1/(↑(32:ℕ):ℝ) := by
    apply pr_unique
    intro a b ha hb
    by_contra ne
    unfold P at ha hb
    exact (bd a b ne).not_gt (abs_lt.mpr (by omega))
  have v : pr Q ≤ 1/(↑(32:ℕ):ℝ) := by
    apply pr_unique
    intro a b ha hb
    by_contra ne
    unfold Q at ha hb
    exact (bd a b ne).not_gt (abs_lt.mpr (by omega))
  apply le_trans _ ((pr_or P Q).trans ((add_le_add u v).trans (by exact le_of_eq (by ring))))
  apply pr_mono
  intro a ha
  change |f a| < _ at ha
  unfold P Q
  rw [abs_lt] at ha
  omega

lemma late_arm (w : Bool → Fin T) (ht : 8*(Fintype.card X+2) ≤ T) (ht' : 2048 ≤ T)
    (b : Binary A) (c : ∀ i j, |C i j| ≤ 40) (hx : ∀ i, |x i| ≤ 2048) :
    pr (fun i => newPrime A C x (Function.update w false i)) ≤ 1/4 := by
  have t : (40:ℤ) ≤ T := by exact_mod_cast (show 40 ≤ T by omega)
  have one {v : ℤ} (e : Bit v) : |v| ≤ T := (digit_bound e 0).trans (by rw [pow_zero]; omega)
  simp only [newPrime,corner_fixed]
  have span : 4*(above T (sampleMinor A C x true w)).card ≤ T := by
    have l : (above T (sampleMinor A C x true w)).card ≤ 2*Fintype.card (X ⊕ Bool) := by
      apply above_matrix _ (by omega) (by simp;omega)
      intro i j
      rw [updateRow_apply]
      split
      · rcases j with j|j
        · exact (hx j).trans (by omega)
        exact box_entry_bound w _
      rcases i with i|i <;> rcases j with j|j
      · exact one (b _ _)
      · exact (c _ _).trans t
      · exact one zero_bit
      exact one (binary_one _ _)
    simp only [Fintype.card_sum,Fintype.card_bool] at l
    omega
  apply le_trans (b:=(↑(above T (sampleMinor A C x true w)).card:ℝ)*(1/(T:ℝ)))
  · apply pr_index
    intro p hp
    by_cases z : (A.det : PF p) = 0
    · rw [pr_false (fun _ hw => hw.1 z)]; positivity
    exact (pr_mono (fun _ hw => hw.2)).trans (corner_mod _ _ _ _ p (mem_filter.mp hp).2 z)
  have hc : 4*(↑(above T (sampleMinor A C x true w)).card:ℝ) ≤ T := by exact_mod_cast span
  have t0 : (0:ℝ) < T := by positivity
  field_simp; linarith

end
end BD.Optim
