import Constants.Cull

/-! Reject two missed directions only when the chosen corner is bad too. -/
namespace BD.Optim.Sieve
open Real Matrix Module Finset Submodule Presentation.DetRange Fast Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
variable {S U : Finset Nat.Primes} {f g : Nat.Primes → ℝ}

theorem screen_pair
    (gp : ∀ p, 0 ≤ g p)
    (budget : (∑ p ∈ S, f p) + 2*∑ p ∈ U, g p ≤ 0.85)
    (P Q : Ω → Prop) (F G : Nat.Primes → Ω → Prop)
    (B : Nat.Primes → Ω → Ω → I → Prop)
    (pf : pr (fun w => ¬P w) ≤ 1/4096)
    (qf : pr (fun w => ¬Q w) ≤ 1/4096)
    (fs : ∀ p ∈ S, pr (F p) ≤ f p)
    (gs : ∀ p ∈ S, pr (G p) ≤ f p)
    (fu : ∀ p ∈ U, (𝔼 z : Ω × Ω, pr (B p z.1 z.2)) ≤ g p) :
    ∃ x y i, P x ∧ Q y ∧ (∀ p ∈ S, ¬F p x ∧ ¬G p y) ∧ (∀ p ∈ U, ¬B p x y i) := by
  let c := ∑ p ∈ S, f p
  let d := ∑ p ∈ U, g p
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
  have du : 0 ≤ d := sum_nonneg fun p _ => gp p
  change c+2*d ≤ _ at budget
  have cp : 0 ≤ 1-1/4096-c := by linarith
  have pos : d < (1-1/4096-c)*(1-1/4096-c) := by
    nlinarith only [budget,sq_nonneg (c-(3/4-1/4096))]

  by_contra bad
  have t : pr (fun z : Ω × Ω => ok P F z.1 ∧ ok Q G z.2) ≤ d := by
    apply le_trans _ (sum_le_sum fu)
    rw [←expect_sum_comm]
    apply expect_le_expect
    intro z _
    rw [←Fintype.expect_const (ι:=I) (flag _)]
    apply pr_union
    intro i good
    by_contra no
    exact bad ⟨z.1,z.2,i,good.1.1,good.2.1,fun p hp => ⟨good.1.2 _ hp,good.2.2 _ hp⟩,
      fun p hp v => no ⟨p,hp,v⟩⟩
  rw [pr_together] at t
  exact pos.not_ge ((mul_le_mul (one P F pf fs) (one Q G qf gs) cp (pr_nn _)).trans t)

lemma price_u {p : Nat.Primes} {a Z : ℕ} [NeZero Z]
    {z : Seeds X a → Seeds X a → Fin Z → ℤ} (sc : ∀ u v, Scatters (z u v)) :
    (𝔼 w : Pairing X a, pr (fun i =>
       defect A p < defect (adjoin A (signal w.1) (signal w.2) (z w.1 w.2 i)) p)) ≤
       pr (loses (a:=a) A p)*pr (loses (a:=a) Aᵀ p)*risk Z p.val := by
  rw [←pr_together,pr,expect_mul]
  apply expect_le_expect
  intro w _
  by_cases h : loses A p w.1 ∧ loses Aᵀ p w.2
  · rw [flag_of _ h,one_mul];exact corner_risk _ _ _ p (sc _ _)
  rw [flag_not _ h,zero_mul,pr_false (fun i hi => (defect_either A _ _ _ p h).not_gt hi)]

end
end BD.Optim.Sieve
