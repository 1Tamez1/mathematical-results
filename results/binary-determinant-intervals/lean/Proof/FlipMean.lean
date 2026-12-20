import Proof.FlipTests

/-! The signed determinant expectation. The drift term is nonnegative
by complementing just one row in the extremizer. Terms with two equal
constant rows vanish. -/
namespace BD.Flip
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] (r : Rate) {A : Matrix (Fin n) (Fin n) ℤ}

lemma E_sum {X Ω : Type} [Fintype X] [Fintype Ω] (μ : Law Ω) (f : X → Ω → ℝ) :
    μ.E (fun w => ∑ i, f i w) = ∑ i, μ.E (f i) := by
  simp only [Law.E,mul_sum]
  exact sum_comm

lemma line_drift (x : Fin n → ℤ) (F : (Fin n → ℤ) →+ ℝ) :
    ((coin r).iid (Fin n)).E (fun w => F (trial x w)) =
      (1-2*r.a)*F x + r.a*F 1 := by
  let G (i : Fin n) (w : Mask n) := F (Pi.single i (trial x w i))
  have eq (w : Mask n) : F (trial x w) = ∑ i, G i w := by
    unfold G; rw [←map_sum,sum_coord]
  have at_i (i : Fin n) :
      ((coin r).iid (Fin n)).E (G i) =
        (1-2*r.a)*F (Pi.single i (x i)) + r.a*F (Pi.single i 1) := by
    rw [(coin r).resample i]
    have q : (Pi.single i (x i) : Fin n → ℤ) + Pi.single i (1-x i) = Pi.single i 1 := by
      ext j; by_cases e : j = i <;> simp [Pi.single_apply,e]
    simp only [coin_E,G,trial,masked,notMem_empty,↓reduceIte,Function.update_self,
      Bool.false_eq_true,←map_add,q,Law.const]
  simp_rw [eq]
  rw [E_sum _ G]
  simp_rw [at_i]
  rw [sum_add_distrib,←mul_sum,←mul_sum,←map_sum,←map_sum,sum_coord]
  rw [show (∑ i : Fin n, Pi.single i (1:ℤ)) = (1:Fin n → ℤ) from sum_coord 1]

def part (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) (w : Table n) :=
  of fun i => if i ∈ s then line A i (w i) else A i

def signed (B : Matrix (Fin n) (Fin n) ℤ) : ℝ := B.det
def meanDet (r : Rate) (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) :=
  (model r n).E fun w => signed (part A s w)

lemma mean_insert (A : Matrix (Fin n) (Fin n) ℤ) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    meanDet r A (insert i s) =
      (1-2*r.a)*meanDet r A s + r.a*meanDet r (A.updateRow i 1) s := by
  unfold meanDet model
  rw [Law.resample _ i,←Law.factor,←Law.factor,←Law.add]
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
  have h := line_drift r (A i) (detAt (part A s w) i)
  simp only [detAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,orig,ones] at h
  simp only [eq,signed]
  exact h

lemma signed_lower (s : Finset (Fin n))
    (ok : ∀ i ∈ s, 0 ≤ signed (A.updateRow i 1)) :
    (1-2*r.a)^s.card * signed A ≤ meanDet r A s := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have e : part A ∅ = fun _ => A := by funext w; ext i j; simp [part]
    rw [meanDet,e,Law.const,card_empty,pow_zero,one_mul]
  | @insert i s hi ih =>
    rw [mean_insert r A hi,card_insert_of_notMem hi,pow_succ',mul_assoc]
    have nonneg : 0 ≤ 1-2*r.a := sub_nonneg.mpr r.half
    have p : 0 ≤ meanDet r (A.updateRow i 1) s := by
      apply le_trans (mul_nonneg (pow_nonneg nonneg _) (ok i (mem_insert_self i s)))
      apply ih
      intro j hj
      have ne : i ≠ j := by rintro rfl; contradiction
      have z : ((A.updateRow i 1).updateRow j 1).det = 0 :=
        det_zero_of_row_eq ne (by rw [updateRow_ne ne,updateRow_self,updateRow_self])
      rw [signed,z,Int.cast_zero]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (ih (fun _ hj => ok _ (mem_insert_of_mem hj))) nonneg) (mul_nonneg r.pos p)

lemma complement_max (b : Binary A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ signed A) (i : Fin n) :
    0 ≤ signed (A.updateRow i 1) := by
  let D := A.updateRow i (1-A i)
  have bin : Binary D := by
    intro j k
    by_cases hi : j = i
    · subst j; unfold D; rw [updateRow_self]
      rcases b i k with u|u <;> simp [Bit,u]
    unfold D; rw [updateRow_ne hi]
    exact b j k
  have e := map_sub (detAt A i) 1 (A i)
  simp only [detAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,updateRow_eq_self] at e
  have q : |signed D| ≤ signed A := maxi _ bin
  change signed D = signed (A.updateRow i 1) - signed A at e
  linarith [(abs_le.mp q).1]

theorem signed_moment (b : Binary A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ signed A) :
    (1-2*r.a)^n * signed A ≤ (model r n).E (fun w => signed (draw A w)) := by
  have e : part A univ = draw A := by funext w; ext i j; simp [part,draw,sample,line]
  simpa only [meanDet,e,card_univ,Fintype.card_fin] using
    signed_lower r (A:=A) univ (fun i _ => complement_max b maxi i)

end
end BD.Flip
