import Proof.Perturb
import Proof.Halving

/-! The cost of the varying integer alphabets telescopes. No stage is
charged the bit length required at the last stage. -/
namespace BD
open Matrix Module Presentation.DetRange Real
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

def bitsAt (t r : ℕ) := 16+t/r/r
def fuel (t r : ℕ) := 4096*r + 128*(t-t/r)

variable {n t r : ℕ}

lemma bits_ge (t r : ℕ) : 16 ≤ bitsAt t r := Nat.le_add_right _ _

lemma Scale.square (h : Scale n t) : (n:ℝ)^2 ≤ (2:ℝ)^t := by
  apply le_trans _ (exp_le_two _)
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h.grow 2)
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) t]

lemma Scale.prime_room (h : Scale n t) (hr : 0 < r) :
    3*((↑(2*n) : ℝ))^2 < base (bitsAt t r) r ^ (2*r) := by
  have tlo := h.tall
  have big : (12 : ℝ) < 2^t :=
    lt_of_lt_of_le (by norm_num : (12:ℝ) < 2^4) (pow_le_pow_right₀ (by norm_num) (by omega))
  have gap : t < bitsAt t r * (r*r) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < r*r)).mp
    rw [bitsAt,Nat.div_div_eq_div_mul]; omega
  have tower : 2^t * (2:ℝ)^t ≤ base (bitsAt t r) r ^ (2*r) := by
    rw [base,← pow_add,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    nlinarith only [gap]
  apply lt_of_lt_of_le _ tower
  push_cast
  rw [show (3:ℝ)*(2*n)^2 = 12*(n:ℝ)^2 by ring]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.square (by norm_num))
    (mul_lt_mul_of_pos_right big (by positivity))

lemma stage_cost (t r : ℕ) :
    6*r*stepCost (bitsAt t r) ≤ 1566*r + 96*(t/r) := by
  rw [stepCost,bitsAt]
  nlinarith only [Nat.div_mul_le_self (t/r) r]

lemma fuel_step (t r : ℕ) :
    6*(r*2)*stepCost (bitsAt t (r*2)) + fuel t r ≤ fuel t (r*2) := by
  have u := stage_cost t (r*2)
  unfold fuel
  rw [← Nat.div_div_eq_div_mul t r 2] at u ⊢
  have := Nat.div_le_self t r
  omega

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}

lemma reduce_dyadic (h : Scale n t) (b : Binary A) (nz : A.det ≠ 0) (j : ℕ)
    (d : deficiency A (4*2^j)) (budget : Fintype.card X + fuel t (2^j) ≤ 2*n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y ≤ Fintype.card X + fuel t (2^j) ∧ Binary B ∧ B.det ≠ 0 ∧
      |A.det| ≤ (2:ℤ)^(12*2^j) * |B.det| ∧ deficiency B 4 := by
  induction j generalizing X with
  | zero =>
    refine ⟨X,inferInstance,inferInstance,A,Nat.le_add_right _ _,b,nz,?_,by simpa using d⟩
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by decide))
  | succ j ih =>
    rw [pow_succ] at d budget ⊢
    let r : ℕ := 2^j*2
    have hr : 2 ≤ r := by
      unfold r
      have : 0 < (2:ℕ)^j := by positivity
      omega
    have cost : 6*r*stepCost (bitsAt t r) + fuel t (2^j) ≤ fuel t r := fuel_step _ _
    have space : Fintype.card X + 6*r*stepCost (bitsAt t r) ≤ 2*n := by
      change Fintype.card X + fuel t r ≤ 2*n at budget
      omega
    obtain ⟨Y,fy,dy,B,byc,bb,nB,dt,defB⟩ :=
      halve b nz d (bits_ge t r) hr space (h.prime_room (by omega))
    have reduced : deficiency B (4*2^j) := by
      rw [show 4*2^j = 2*(2^j*2) by ring]; exact defB
    have st : Fintype.card Y + fuel t (2^j) ≤ Fintype.card X + fuel t (2^j*2) := by
      rw [byc,Nat.add_assoc]
      exact Nat.add_le_add_left cost _
    obtain ⟨Z,_,_,C,cc,bc,nC,ct,dd⟩ := ih bb nB reduced (st.trans budget)
    refine ⟨Z,inferInstance,inferInstance,C,cc.trans st,bc,nC,dt.trans ?_,dd⟩
    apply le_trans (mul_le_mul_of_nonneg_left ct (by positivity))
    rw [← mul_assoc,← pow_add,show 6*(2^j*2)+12*2^j = 12*(2^j*2) by ring]

theorem reduce_deficiency (h : Scale n t) (b : Binary A) (nz : A.det ≠ 0)
    (d : deficiency A (4*t)) (sz : Fintype.card X = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y ≤ n + 8320*t ∧ Binary B ∧ B.det ≠ 0 ∧
      |A.det| ≤ (2:ℤ)^(24*t) * |B.det| ∧ deficiency B 4 := by
  let j := Nat.log 2 t + 1
  have large := h.large
  have tl := h.tall
  have lo : t < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have hi : 2^j ≤ 2*t := by
    unfold j; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  have fuel_le : fuel t (2^j) ≤ 8320*t := by
    have := Nat.sub_le t (t/2^j)
    unfold fuel; omega
  have dd : deficiency A (4*2^j) := fun p => (d p).trans (by omega)
  obtain ⟨Y,_,_,B,c,bb,nB,det,done⟩ := reduce_dyadic h b nz j dd (by omega)
  refine ⟨Y,inferInstance,inferInstance,B,by omega,bb,nB,det.trans ?_,done⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (by omega)) (abs_nonneg _)

/-- The simultaneous large determinant and *constant* deficiency are
consequences, not premises, of this theorem. -/
theorem constant_deficiency [NeZero n] {A : Matrix (Fin n) (Fin n) ℤ}
    (h : Scale n t) (b : Binary A) (pos : 0 < vol A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ vol A) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y ≤ n + 8320*t ∧ Binary B ∧ B.det ≠ 0 ∧
      |A.det| ≤ (2:ℤ)^(30*t) * |B.det| ∧ deficiency B 4 := by
  obtain ⟨B,bb,nB,d,det⟩ := perturb h b pos maxi
  obtain ⟨Y,_,_,C,c,bc,nC,ct,done⟩ := reduce_deficiency h bb nB d (Fintype.card_fin _)
  refine ⟨Y,inferInstance,inferInstance,C,c,bc,nC,det.trans ?_,done⟩
  apply le_trans (mul_le_mul_of_nonneg_left ct (by positivity))
  rw [← mul_assoc,← pow_add,show 6*t+24*t = 30*t by omega]
end
end BD
