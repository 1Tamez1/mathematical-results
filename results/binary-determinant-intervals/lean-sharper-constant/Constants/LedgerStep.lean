import Constants.Ledger

/-! Local verification of a backwards price step. The pivot exponent
uses the deficiency of this prime, rather than a common cutoff. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w t : ℕ} {u v : ℕ → ℝ} {C : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}

structure Transition (w : ℕ) (u v : ℕ → ℝ) (r : Rate) : Prop where
  pos : 0 < 1-2*r.a
  more : ∀ d, v d ≤ u d
  pay : ∀ d, 1 ≤ d → (v (d+1)-v d)*(1-r.a)^(w+d) ≤ (1-2*r.a)*(u d-v d)

theorem exposure_expect (hv : ScalePrice v) (b : Binary A) (size : s.card+w=n)
    (x : Fin n → ℤ) (bx : ∀ j, Bit (x j)) (step : Transition w u v r) :
    ((coin r).iid (Fin n)).E (fun z => rowExposure v A s (trial x z)) ≤
      (1-2*r.a)*(ledger u A s - ledger v A s) := by
  let μ := (coin r).iid (Fin n)
  have cmp (p : Nat.Primes) : μ.E (fun z => chargeAt v A s p (trial x z)) ≤
      (1-2*r.a)*(u (arrears A s p)-v (arrears A s p)) := by
    unfold chargeAt
    rw [μ.factor]
    rcases Nat.eq_zero_or_pos (arrears A s p) with z|pos
    · rw [z,zero_add,←hv.flat,sub_self,zero_mul]
      exact mul_nonneg step.pos.le (sub_nonneg.mpr (step.more _))
    apply le_trans _ (step.pay _ pos)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hv.mono (Nat.le_succ _)))
    apply biased_pivots r x bx (rows (PF p) A s) (w + arrears A s p)
    have h := rows_rank_le (K:=PF p) A s
    rw [Fintype.card_fin];unfold arrears countAt;omega
  unfold rowExposure
  rw [law_sum _ _ (fun p z => chargeAt v A s p (trial x z))]
  apply (sum_le_sum (s:=divisors A.det) (fun p _ => cmp p)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (ledger_gap b step.more s) step.pos.le

section
variable {Ω : Type} [Fintype Ω] {D h G F : ℝ} {μ : Law Ω}
  {val new charge : Ω → ℝ}

theorem backward_score [Nonempty Ω]
    (hd : 0 ≤ D) (room : F ≤ C)
    (mean : h*D ≤ μ.E val) (maxi : ∀ z, val z ≤ D) (pos : ∀ z, 0 ≤ val z)
    (ps : ∀ z, 0 ≤ charge z) (step : ∀ z, new z ≤ F + charge z)
    (cost : μ.E charge ≤ h*(G-F)) :
    ∃ z, h*(D*(C-G)) ≤ val z*(C-new z) := by
  let score z := val z*(C-new z)
  have base : h*(D*(C-G)) + D*μ.E charge ≤ (C-F)*μ.E val := by
    apply le_trans _ (mul_le_mul_of_nonneg_left mean (sub_nonneg.mpr room))
    linarith only [mul_le_mul_of_nonneg_left cost hd]
  rw [←μ.factor,←μ.factor] at base
  have e : μ.E (fun z => (C-F)*val z) ≤ μ.E score + μ.E (fun z => D*charge z) := by
    rw [←μ.add]
    apply μ.mono
    intro z
    unfold score
    linarith only [mul_le_mul_of_nonneg_left (step z) (pos z),
      mul_le_mul_of_nonneg_right (maxi z) (ps z)]
  have paid := le_of_add_le_add_right (base.trans e)
  obtain ⟨z,_,top⟩ := exists_max_image univ score univ_nonempty
  exact ⟨z,paid.trans ((μ.mono (g:=fun _ => score z)
    (fun a => top a (mem_univ _))).trans (μ.const _).le)⟩
end

theorem backward_row [NeZero n] (hv : ScalePrice v) (b : Binary A) (nz : A.det ≠ 0)
    (hi : i ∉ s) (size : s.card+w=n) (step : Transition w u v r)
    (room : ledger u A s ≤ C) :
    ∃ B : Square n, Binary B ∧
      (1-2*r.a)*(vol A*(C-ledger u A s)) ≤ vol B*(C-ledger v B (insert i s)) := by
  let F := detAt A i
  obtain ⟨x,bx,best⟩ := line_best F
  have large : vol A ≤ |F x| := by
    have e : F (A i) = (A.det:ℝ) := by simp [F,detAt]
    have w := best (A i) (b i)
    rw [e] at w
    exact w
  let B (z : Mask n) := A.updateRow i (trial x z)
  let μ := (coin r).iid (Fin n)
  obtain ⟨z,good⟩ := backward_score (μ:=μ) (val:=fun z => vol (B z))
    (new:=fun z => ledger v (B z) (insert i s)) (abs_nonneg _)
    ((ledger_mono b step.more s).trans room) (line_paid r F x bx best)
    (fun z => best _ (trial_bit bx z)) (fun z => abs_nonneg _)
    (fun z => exposure_nn hv _ _ (trial x z)) (fun z => ledger_step hv nz hi _)
    (exposure_expect hv b size x bx step)
  exact ⟨B z,update_bit b (trial_bit bx z) i,(mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right large (sub_nonneg.mpr room)) step.pos.le).trans good⟩

end
end BD.Optim.Flex
