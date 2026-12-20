import Proof.Mixing

/-! A finite independent-row experiment giving both anti-concentration
over every field and retention of an absolute determinant. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {X Ω : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Ω] [Nonempty Ω]
  {t : ℕ}

structure Sampler (t : ℕ) (f : X → Ω → X → ℤ) (A : Matrix X X ℤ) : Prop where
  bits : ∀ i w j, Bit (f i w j)
  diffuse : ∀ i, Diffuse t (f i)
  mean : ∀ i (L : (X → ℤ) →+ ℝ), keep (Fintype.card X)^t * |L (A i)| ≤
    𝔼 w, |L (f i w)|

theorem sampler_exists (A : Matrix X X ℤ) (b : Binary A) (t : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : X → Ω → X → ℤ), Sampler t f A := by
  induction t with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun i _ => A i,fun i _ j => b i j,?_,?_⟩
    · intro i K _ V y m l _ _
      rw [blur,pow_zero,one_mul,add_sub_cancel]
      exact pr_le _
    intro i L
    rw [pow_zero,one_mul,Fintype.expect_const]
  | succ t ih =>
    obtain ⟨Ω,_,_,f,h⟩ := ih
    refine ⟨Toss X × Ω,inferInstance,inferInstance,fun i u => refresh (f i u.2) u.1,
      fun i u j => refresh_bit _ (h.bits i u.2) u.1 j,fun i => (h.diffuse i).next,?_⟩
    intro i L
    rw [pow_succ',mul_assoc,avg_prod,expect_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (h.mean i L) (keep_nn Fintype.card_pos))
    rw [mul_expect]
    exact expect_le_expect fun w _ => avg_refresh _ _

def sample (f : X → Ω → X → ℤ) (w : X → Ω) : Matrix X X ℤ := of fun i => f i (w i)

lemma Sampler.binary {A : Matrix X X ℤ} {f : X → Ω → X → ℤ} (h : Sampler t f A)
    (w : X → Ω) : Binary (sample f w) := fun i j => h.bits i _ j

def vol (A : Matrix X X ℤ) : ℝ := |(A.det : ℝ)|

theorem Sampler.retention {A : Matrix X X ℤ} {f : X → Ω → X → ℤ} (h : Sampler t f A) :
    (keep (Fintype.card X)^t)^(Fintype.card X) * vol A ≤ 𝔼 w, vol (sample f w) := by
  let g (s : Finset X) (w : X → Ω) : Matrix X X ℤ := of fun i => if i ∈ s then f i (w i) else A i
  have aux (s : Finset X) :
      (keep (Fintype.card X)^t)^s.card * vol A ≤ 𝔼 w, vol (g s w) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : g ∅ = fun _ => A := by funext w; ext i j; simp [g]
      rw [e,card_empty,pow_zero,one_mul,Fintype.expect_const]
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left ih (pow_nonneg (keep_nn Fintype.card_pos) _))
      rw [mul_expect,resample i (fun w => vol (g (insert i s) w))]
      apply expect_le_expect
      intro w _
      have e : (g s w).updateRow i (A i) = g s w := by
        have ei : g s w i = A i := by ext j; simp [g,hi]
        exact ei ▸ updateRow_eq_self (g s w) i
      have u (a : Ω) : g (insert i s) (Function.update w i a) =
          (g s w).updateRow i (f i a) := by
        ext j k
        by_cases hj : j = i
        · subst j; simp [g]
        simp [g,hj]
      have m := h.mean i (detAt (g s w) i)
      simp only [detAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,e] at m
      simp only [u,vol]
      exact m
  have eq : g univ = sample f := by funext w; ext i j; simp [g,sample]
  simpa only [card_univ,eq] using aux univ

end
end BD
