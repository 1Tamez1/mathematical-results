import Proof.TrialHalve
import Proof.Reduction

/-! A fixed schedule, independent of all sampled ranks and scores. -/
namespace BD.Trial
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

variable {S : State} {n t j : ℕ}

def contract (E : Policy) (t j : ℕ) : State → Draw State :=
  Nat.rec (motive:=fun _ => State → Draw State) Draw.pure
    (fun i next S =>
      let r := 2^i*2
      (repeatStep E (bitsAt t r) S (6*r)).bind next) j

def Reduced (S : State) (budget loss : ℕ) (D : State) :=
  D.n ≤ S.n + budget ∧ D.A.det ≠ 0 ∧
  |S.A.det| ≤ (2:ℤ)^loss * |D.A.det| ∧ deficiency D.A 4

lemma contract_bound (E : Policy) (h : Scale n t) (nz : S.A.det ≠ 0)
    (d : deficiency S.A (4*2^j)) (budget : S.n + fuel t (2^j) ≤ 2*n) :
    rate^(24*2^j) ≤ (contract E t j S).prob (Reduced S (fuel t (2^j)) (12*2^j)) := by
  induction j generalizing S with
  | zero =>
    have me : Reduced S (fuel t (2^0)) (12*2^0) S :=
      ⟨Nat.le_add_right _ _,nz,le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by decide)),
       by simpa using d⟩
    change _ ≤ (Draw.pure S).prob _
    rw [Draw.pure_prob,flag_of _ me]
    exact pow_le_one₀ rate_pos.le rate_le
  | succ j ih =>
    rw [pow_succ] at d budget ⊢
    let r := 2^j*2
    have hr : 2 ≤ r := by
      unfold r
      have : 0 < (2:ℕ)^j := by positivity
      omega
    have cost : 6*r*stepCost (bitsAt t r) + fuel t (2^j) ≤ fuel t r := fuel_step _ _
    have space : S.n + 6*r*stepCost (bitsAt t r) ≤ 2*n := by
      change S.n + fuel t r ≤ 2*n at budget
      omega
    have v := halve_bound E nz d (bits_ge t r) hr space (h.prime_room (by omega))
    change rate^(24*(2^j*2)) ≤
      ((repeatStep E (bitsAt t r) S (6*r)).bind (contract E t j)).prob _
    rw [show 24*(2^j*2) = 2*(6*r)+24*2^j by unfold r; ring,pow_add]
    apply Draw.bind_ge v (pow_nonneg rate_pos.le _)
    rintro B ⟨eq,nB,dt,defB⟩
    have reduced : deficiency B.A (4*2^j) := by
      rw [show 4*2^j = 2*(2^j*2) by ring]; exact defB
    have st : B.n + fuel t (2^j) ≤ S.n + fuel t (2^j*2) := by
      rw [eq,Nat.add_assoc]
      exact Nat.add_le_add_left cost _
    apply (ih nB reduced (st.trans budget)).trans
    apply Draw.mono
    rintro C ⟨cc,nC,ct,dd⟩
    refine ⟨cc.trans st,nC,dt.trans ?_,dd⟩
    apply le_trans (mul_le_mul_of_nonneg_left ct (by positivity))
    rw [← mul_assoc,← pow_add,show 6*(2^j*2)+12*2^j = 12*(2^j*2) by ring]

def reduce (E : Policy) (t : ℕ) := contract E t (Nat.log 2 t+1)

theorem reduce_bound (E : Policy) (h : Scale n t) (nz : S.A.det ≠ 0)
    (d : deficiency S.A (4*t)) (sz : S.n = n) :
    rate^(48*t) ≤ (reduce E t S).prob (Reduced S (8320*t) (24*t)) := by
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
  have dd : deficiency S.A (4*2^j) := fun p => (d p).trans (by omega)
  apply (pow_le_pow_of_le_one rate_pos.le rate_le
    (show 24*2^j ≤ 48*t by omega)).trans
  apply (contract_bound E h nz dd (by omega)).trans
  apply Draw.mono
  rintro B ⟨c,nB,det,done⟩
  refine ⟨le_trans c (Nat.add_le_add_left fuel_le _),nB,det.trans ?_,done⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (by omega)) (abs_nonneg _)

end
end BD.Trial
