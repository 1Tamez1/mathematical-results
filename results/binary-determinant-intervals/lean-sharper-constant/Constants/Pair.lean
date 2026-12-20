import Constants.Tiers

/-! A bilinear selection principle. For the primes at the target
defect either direction is sufficient. Above it both are required. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

section Pair
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

lemma pr_together (P Q : Ω → Prop) :
    pr (fun z : Ω × Ω => P z.1 ∧ Q z.2) = pr P * pr Q := by
  rw [pr,avg_prod,pr,pr,expect_mul]
  apply expect_congr rfl
  intro w _
  rw [mul_expect]
  apply expect_congr rfl
  intro v _
  by_cases hw : P w <;> simp [hw,flag]

lemma pr_complement (P : Ω → Prop) :
    pr P + pr (fun w => ¬P w) = 1 := by
  rw [pr,pr,←expect_add_distrib,← Fintype.expect_const (ι:=Ω) (1:ℝ)]
  apply expect_congr rfl
  intro w _
  by_cases hw : P w <;> simp [hw,flag]

theorem pair_choice {S U : Finset Nat.Primes} {f : Nat.Primes → ℝ}
    (fx : ∀ p, 0 ≤ f p) (budget : (∑ p ∈ S, f p) + ∑ p ∈ U, f p ≤ 0.74)
    (P Q : Ω → Prop) (F G : Nat.Primes → Ω → Prop)
    (pf : pr (fun w => ¬P w) ≤ 1/4096)
    (qf : pr (fun w => ¬Q w) ≤ 1/4096)
    (fs : ∀ p ∈ S, pr (F p) ≤ f p)
    (gs : ∀ p ∈ S, pr (G p) ≤ f p)
    (fu : ∀ p ∈ U, pr (F p) * pr (G p) ≤ f p) :
    ∃ x y, P x ∧ Q y ∧ (∀ p ∈ S, ¬F p x ∧ ¬G p y) ∧ (∀ p ∈ U, ¬(F p x ∧ G p y)) := by
  let c := ∑ p ∈ S, f p
  let d := ∑ p ∈ U, f p
  let ok (A : Ω → Prop) (B : Nat.Primes → Ω → Prop) (x : Ω) := A x ∧ ∀ p ∈ S, ¬B p x
  have one (A : Ω → Prop) (B : Nat.Primes → Ω → Prop) (ap : pr (fun w => ¬A w) ≤ 1/4096)
      (bs : ∀ p ∈ S, pr (B p) ≤ f p) : 1-1/4096-c ≤ pr (ok A B) := by
    have t : pr (fun w => ¬ok A B w) ≤ 1/4096+c := by
      apply le_trans (b:=pr (fun w => (¬A w) ∨ ∃ p ∈ S, B p w))
      · apply pr_mono
        intro w h
        by_cases u : A w
        · exact Or.inr (by by_contra v;exact h ⟨u,fun p a b => v ⟨p,a,b⟩⟩)
        exact Or.inl u
      apply (pr_or _ _).trans
      exact add_le_add ap ((pr_union S B (fun _ x => x)).trans (sum_le_sum bs))
    linarith only [t,pr_complement (ok A B)]
  have du : 0 ≤ d := sum_nonneg fun p _ => fx p
  change c+d ≤ _ at budget
  have cp : 0 ≤ 1-1/4096-c := by linarith
  have pos : d < (1-1/4096-c)*(1-1/4096-c) := by
    nlinarith only [budget,sq_nonneg (c-(1/2-1/4096))]
  by_contra bad
  let J (p : Nat.Primes) (z : Ω × Ω) := F p z.1 ∧ G p z.2
  have t : pr (fun z : Ω × Ω => ok P F z.1 ∧ ok Q G z.2) ≤ d := by
    apply (pr_union U J ?_).trans
    · apply sum_le_sum
      intro p hp; unfold J; rw [pr_together]; exact fu _ hp
    intro z h
    by_contra no
    exact bad ⟨z.1,z.2,h.1.1,h.2.1,fun p hp => ⟨h.1.2 _ hp,h.2.2 _ hp⟩,
      fun p hp v => no ⟨p,hp,v⟩⟩
  rw [pr_together] at t
  exact pos.not_ge ((mul_le_mul (one P F pf fs) (one Q G qf gs) cp (pr_nn _)).trans t)

end Pair

end
end BD.Optim
