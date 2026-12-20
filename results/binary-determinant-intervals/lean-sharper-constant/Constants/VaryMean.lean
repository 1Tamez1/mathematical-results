import Constants.Vary

/-! The row-drift proof of Proof.FlipMean with a separate rate for
each row. The rank-one mean shift still contributes nonnegatively. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] (r : Fin n → Rate) {A : Square n}

def vary (r : Fin n → Rate) := product (fun i => (coin (r i)).iid (Fin n))

def partialMean (r : Fin n → Rate) (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) :=
  (vary r).E fun w => signed (part A s w)

lemma insert_law (A : Matrix (Fin n) (Fin n) ℤ) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    partialMean r A (insert i s) =
      (1-2*(r i).a)*partialMean r A s + (r i).a*partialMean r (A.updateRow i 1) s := by
  unfold partialMean vary
  rw [resample _ i,←Law.factor,←Law.factor,←Law.add]
  congr 1
  funext w
  have eq (x : Mask n) : part A (insert i s) (Function.update w i x) =
      (part A s w).updateRow i (trial (A i) x) := by
    ext j k
    by_cases hj : j = i
    · subst j; simp [part,line]
    simp [part,hj]
  have orig : (part A s w).updateRow i (A i) = part A s w := by
    have e : part A s w i = A i := by ext j; simp [part,hi]
    exact e ▸ updateRow_eq_self (part A s w) i
  have ones : (part A s w).updateRow i 1 = part (A.updateRow i 1) s w := by
    ext j k
    by_cases hj : j = i
    · subst j; simp [part,hi]
    simp [part,hj,line]
  have h := line_drift (r i) (A i) (detAt (part A s w) i)
  simp only [detAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,orig,ones] at h
  simp only [eq,signed]
  exact h

lemma drift_bound (s : Finset (Fin n))
    (ok : ∀ i ∈ s, 0 ≤ signed (A.updateRow i 1)) :
    (∏ i ∈ s, (1-2*(r i).a)) * signed A ≤ partialMean r A s := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have e : part A ∅ = fun _ => A := by funext w; ext i j; simp [part]
    rw [partialMean,e,Law.const,prod_empty,one_mul]
  | @insert i s hi ih =>
    rw [insert_law r A hi,prod_insert hi,mul_assoc]
    have nonneg : 0 ≤ 1-2*(r i).a := sub_nonneg.mpr (r i).half
    have p : 0 ≤ partialMean r (A.updateRow i 1) s := by
      apply le_trans (mul_nonneg (prod_nonneg fun j _ => sub_nonneg.mpr (r j).half) (ok i (mem_insert_self i s)))
      apply ih
      intro j hj
      have ne : i ≠ j := by rintro rfl; contradiction
      have z : ((A.updateRow i 1).updateRow j 1).det = 0 :=
        det_zero_of_row_eq ne (by rw [updateRow_ne ne,updateRow_self,updateRow_self])
      rw [signed,z,Int.cast_zero]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (ih (fun _ hj => ok _ (mem_insert_of_mem hj))) nonneg) (mul_nonneg (r i).pos p)

theorem variable_moment (b : Binary A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ signed A) :
    (∏ i, (1-2*(r i).a)) * signed A ≤ (vary r).E (fun w => signed (draw A w)) := by
  have e : part A univ = draw A := by funext w; ext i j; simp [part,draw,sample,line]
  simpa only [partialMean,e] using
    drift_bound r (A:=A) univ (fun i _ => complement_max b maxi i)


end
end BD.Optim.Flex
