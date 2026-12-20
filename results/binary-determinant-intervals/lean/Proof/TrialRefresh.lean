import Proof.Perturb
import Proof.TrialStep
import Proof.Endpoints

/-! The concrete finite coordinate-update experiment and the fraction
of its seeds retaining both real volume and modular rank. -/
namespace BD.Trial
open Finset Matrix Real Presentation.DetRange
open scoped Classical BigOperators
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {t n : ℕ}

structure Tape (X : Type) where
  Ω : Type
  [count : Fintype Ω]
  [ne : Nonempty Ω]
  row : X → Ω → X → ℤ

attribute [instance] Tape.count Tape.ne

def tick (P : Tape X) : Tape X :=
  ⟨Toss X × P.Ω, fun i u => refresh (P.row i u.2) u.1⟩

def updates (A : Matrix X X ℤ) (t : ℕ) : Tape X :=
  Nat.rec (motive:=fun _ => Tape X) ⟨Unit,fun i _ => A i⟩ (fun _ P => tick P) t

theorem sampler {A : Matrix X X ℤ} (b : Binary A) (t : ℕ) :
    Sampler t (updates A t).row A := by
  induction t with
  | zero =>
    rw [show updates A 0 = ⟨Unit,fun i _ => A i⟩ from rfl]
    refine ⟨fun i _ j => b i j,?_,?_⟩
    · intro i K _ V y m l _ _
      rw [blur,pow_zero,one_mul,add_sub_cancel]
      exact pr_le _
    intro i L
    dsimp only
    rw [pow_zero,one_mul,Fintype.expect_const]
  | succ t h =>
    rw [show updates A (t+1) = tick (updates A t) from rfl]
    dsimp only [tick]
    refine ⟨fun i u j => refresh_bit _ (h.bits i u.2) u.1 j,fun i => (h.diffuse i).next,?_⟩
    intro i L
    rw [pow_succ',mul_assoc,avg_prod,expect_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (h.mean i L) (keep_nn Fintype.card_pos))
    rw [mul_expect]
    exact expect_le_expect fun w _ => avg_refresh _ _

lemma slack (h : Scale n t) :
    exp (-3*t) + 2 * exp (-4*t) ≤ exp (-2*t)/2 := by
  have tn : (1000000:ℝ) ≤ t := by exact_mod_cast h.tall
  have hl : exp (-4*t) ≤ exp (-3*t) := exp_monotone (by linarith)
  have ht : (6:ℝ) ≤ exp t := le_trans (by linarith) (add_one_le_exp _)
  have e : 6*exp (-3*t) ≤ exp t * exp (-3*t) :=
    mul_le_mul_of_nonneg_right ht (exp_pos _).le
  rw [← exp_add,show (t:ℝ) + -3*t = -2*t by ring] at e
  linarith

variable [NeZero n] {Ω : Type} [Fintype Ω] [Nonempty Ω]
  {A : Square n} {f : Fin n → Ω → Fin n → ℤ}

def Initial (A : Square n) (t : ℕ) (B : State) :=
  B.n = n ∧ B.A.det ≠ 0 ∧ deficiency B.A (4*t) ∧ |A.det| ≤ (2:ℤ)^(6*t)*|B.A.det|

def stateAt (u : Sampler t f A) (w : Fin n → Ω) : State :=
  ⟨Fin n,sample f w,u.binary w⟩

lemma initial_bound (h : Scale n t) (u : Sampler t f A) (pos : 0 < vol A)
    (maxi : ∀ B : Square n, Binary B → vol B ≤ vol A) :
    exp (-2*t)/2 ≤ pr (fun w => Initial A t (stateAt u w)) := by
  let E (w : Fin n → Ω) := (sample f w).det ≠ 0 ∧ ¬deficiency (sample f w) (4*t)
  let G (w : Fin n → Ω) := Initial A t (stateAt u w)
  have pt (w : Fin n → Ω) :
      vol (sample f w) ≤ exp (-3*t) * vol A + flag (E w)*vol A + flag (G w)*vol A := by
    have ne := mul_nonneg (flag_nn (G w)) pos.le
    have first := mul_nonneg (exp_pos (-3*t)).le pos.le
    have sec := mul_nonneg (flag_nn (E w)) pos.le
    by_cases hw : E w
    · rw [flag_of _ hw,one_mul]
      linarith only [maxi _ (u.binary w),first,ne]
    by_cases hg : G w
    · rw [flag_of _ hg,one_mul]
      linarith only [maxi _ (u.binary w),first,sec]
    apply le_add_of_le_of_nonneg _ ne
    apply le_add_of_le_of_nonneg _ sec
    by_cases nz : (sample f w).det = 0
    · rw [vol,nz,Int.cast_zero,abs_zero]; exact first
    by_contra! big
    apply hg
    refine ⟨Fintype.card_fin _,nz,by by_contra nd; exact hw ⟨nz,nd⟩,?_⟩
    have div : exp (3*t) ≤ (2:ℝ)^(6*t) := by
      apply le_trans _ (exp_le_two _)
      rw [exp_le_exp]; push_cast; linarith
    rw [neg_mul,exp_neg,inv_mul_lt_iff₀ (exp_pos _)] at big
    have res := big.le.trans (mul_le_mul_of_nonneg_right div
      (show 0 ≤ vol (sample f w) from abs_nonneg _))
    unfold vol at res
    change |A.det| ≤ (2:ℤ)^(6*t)*|(sample f w).det|
    exact_mod_cast res
  have upper := expect_le_expect (s:=univ) (fun w _ => pt w)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,←expect_mul,←expect_mul] at upper
  have ur := u.retention
  rw [Fintype.card_fin] at ur
  have low := (mul_le_mul_of_nonneg_right (keep_full (n:=n) (by have := h.size; omega) t)
    pos.le).trans (ur.trans upper)
  rw [← add_mul,← add_mul] at low
  have l : exp (-2*t) ≤ exp (-3*t) + pr E + pr G := le_of_mul_le_mul_right low pos
  change _ ≤ pr G
  linarith only [l,slack h,(show pr E ≤ _ from exceptional h u)]

def perturbation (b : Binary A) (t : ℕ) := Draw.sample (stateAt (sampler b t))

theorem perturbation_bound (h : Scale n t) (b : Binary A) (pos : 0 < vol A)
    (maxi : ∀ B : Square n, Binary B → vol B ≤ vol A) :
    exp (-2*t)/2 ≤ (perturbation b t).prob (Initial A t) := by
  rw [perturbation,Draw.sample_prob]
  exact initial_bound h _ pos maxi

end
end BD.Trial
