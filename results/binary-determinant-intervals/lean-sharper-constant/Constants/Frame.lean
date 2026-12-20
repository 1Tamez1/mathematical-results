import Constants.Sieve

/-! A primitive binary-core frame. Only two entries have growing height.
Both are nonnegative and lie in a single row. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

variable {T : ℕ} [NeZero T]

lemma safe_corners (hn : 8192 ≤ n) (h : Tame A n 1)
    (hi : 20*Fintype.card X ≤ 21*n) (C : Matrix X Bool ℤ)
    (c : ∀ i j, |C i j| ≤ 40) (ht : 8*(Fintype.card X+2) ≤ T) :
    ∃ (x : X → ℤ) (w : Bool → Fin T), (∀ i, |x i| ≤ 4) ∧
      |A.det| ≤ |sampleMinor A C x true w| ∧
      ∀ p : Nat.Primes, vec (PF p) (corners x w) ∉ topSpan (PF p) A C := by
  let U := divisors A.det
  let S := below T \ U
  let F := fillFails T A C
  have large := h.low
  have st : 8192 ≤ T := by omega
  have uc : U.card ≤ n := by
    have := tame_count hn h hi
    unfold U;omega
  have sc : S.card ≤ T := by
    apply (card_le_card (sdiff_subset (s:=below T) (t:=U))).trans
    rw [below,card_subtype]
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico]; omega
  have p1 : pr (fun w => ∃ p ∈ U, F p w) ≤ (∑ p ∈ U, invp p^2) + 0.24 :=
    (pr_union U F (fun _ x => x)).trans
      ((sum_le_sum (fun p hp => old_cost hn h C p hp)).trans (sieve_old hn (by omega) U uc))
  have p2 : pr (fun w => ∃ p ∈ S, F p w) ≤ (∑ p ∈ S, invp p^2) + 0.004 :=
    (pr_union S F (fun _ x => x)).trans
      ((sum_le_sum (fun p hp => unused_cost h.nz C p (mem_sdiff.mp hp).2)).trans
        (sieve_unused st S sc))
  have both : (∑ p ∈ U, invp p^2) + ∑ p ∈ S, invp p^2 ≤ 0.472 := by
    rw [← sum_union (show Disjoint U S from disjoint_left.mpr
      fun _ hu hs => (mem_sdiff.mp hs).2 hu)]
    exact prime_squares _
  let lateP (z : Seeds X 8 × (Bool → Fin T)) := newPrime A C (signal z.1) z.2
  let tiny (z : Seeds X 8 × (Bool → Fin T)) := |sampleMinor A C (signal z.1) true z.2| < |A.det|
  have p3 : pr lateP ≤ 1/4 := by
    rw [pr,avg_prod]
    apply expect_le univ_nonempty
    intro w _
    exact late_cost A C (signal w) ht (by omega) h.binary c (fun i => digit_limits (w i))
  have p4 : pr tiny ≤ 0.001 := by
    rw [pr,avg_prod]
    apply expect_le univ_nonempty
    intro w _
    apply (corner_retain (T:=T) A C (signal w)).trans
    have t : (8192:ℝ) ≤ T := by exact_mod_cast st
    rw [div_le_iff₀ (by linarith : (0:ℝ)<T)]; linarith
  have u : pr (fun w => (∃ p ∈ U, F p w) ∨ (∃ p ∈ S, F p w) ∨ lateP w ∨ tiny w) < 1 := by
    apply lt_of_le_of_lt ((pr_or _ _).trans
      (add_le_add p1 ((pr_or _ _).trans (add_le_add p2 ((pr_or _ _).trans (add_le_add p3 p4))))))
    linarith only [both]
  obtain ⟨z,ok⟩ := pr_exists u
  have r : |A.det| ≤ |sampleMinor A C (signal z.1) true z.2| :=
    le_of_not_gt (fun e => ok (.inr (.inr (.inr e))))
  refine ⟨signal z.1,z.2,fun i => digit_limits _,r,?_⟩
  intro p hp
  by_cases old : p ∈ U
  · exact ok (.inl ⟨p,old,hp⟩)
  by_cases sm : p.val ≤ T
  · exact ok (.inr (.inl ⟨p,mem_sdiff.mpr ⟨mem_below.mpr sm,old⟩,hp⟩))
  have nz : sampleMinor A C (signal z.1) true z.2 ≠ 0 := by
    intro e;rw [e,abs_zero] at r;exact h.nz (abs_nonpos_iff.mp r)
  have both0 (i : Bool) : (sampleMinor A C (signal z.1) i z.2 : PF p) = 0 :=
    dependent_row (top_right _) _ hp
  exact ok (.inr (.inr (.inl ⟨p,mem_filter.mpr
    ⟨(mem_divisors nz).mpr (both0 _),lt_of_not_ge sm⟩,
    fun a => old ((mem_divisors h.nz).mpr a),both0 _⟩)))

theorem two_scalar_frame (hn : 8192 ≤ n) (h : Tame A n 1)
    (hi : 20*Fintype.card X ≤ 21*n) (ht : 8*(Fintype.card X+2) ≤ T) :
    ∃ (C : Matrix X Bool ℤ) (x : X → ℤ) (w : Bool → Fin T),
      (∀ i j, |C i j| ≤ 40) ∧ (∀ i, |x i| ≤ 4) ∧
      let B := (BD.start A C).updateRow (Sum.inr true) (corners x w)
      PrimitiveAt B (Sum.inr false) ∧ |A.det| ≤ |cof B (Sum.inr false) (Sum.inr false)| := by
  obtain ⟨C,c,hc⟩ := short_columns hn h hi
  obtain ⟨x,w,bx,det,good⟩ := safe_corners hn h hi C c ht
  let B := (BD.start A C).updateRow (Sum.inr true) (corners x w)
  have e : insert (Sum.inr true) (topSet X Bool) = univ.erase (Sum.inr false) := by
    ext (i|i)
    · simp
    cases i <;> simp
  have primitive := grow_primitive hc (top_right true) _ good
  rw [e] at primitive
  have row : B (Sum.inr false) = pick (Sum.inr false) :=
    (updateRow_ne (by simp)).trans (start_bot C _ (bot_right _))
  refine ⟨C,x,w,c,bx,primitive_iff_completion.mp primitive,?_⟩
  change _ ≤ |cof B _ _|
  rw [cof,←row,updateRow_eq_self]
  exact det

end
end BD.Optim
