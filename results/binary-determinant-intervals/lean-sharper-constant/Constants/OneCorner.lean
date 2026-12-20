import Constants.LastDigit
import Constants.FastPrime

/-! A primitive frame with just one unrestricted corner in [0,T). -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

variable {T : ℕ} [NeZero T]
def place (h : 32 ≤ T) (u : Fin 32) (v : Fin T) (j : Bool) : Fin T :=
  if j then u.castLE h else v

abbrev Draw (X : Type) (T : ℕ) := Seeds X 4096 × (Fin 32 × Fin T)

theorem low_arm (hn : 65536 ≤ n) (h : Tame A n 1)
    {C : Matrix X Bool ℤ} (fr : Fresh A (firstWidth n) (Cᵀ true))
    (al : Along A (Cᵀ true) (firstWidth n) (Cᵀ false))
    {S : Finset Nat.Primes} (s : 25*S.card ≤ 246*n) (ht : 32 ≤ T) :
    pr (fun w : Draw X T => ∃ p ∈ S, vec (PF p)
      (corners (signal w.1) (place ht w.2.1 w.2.2)) ∈ topSpan (PF p) A C) ≤ 0.684 := by
  let k := 2048*(n/96)
  let y := 1/√(3*k+1:ℝ)
  have ry : √(↑(19*n:ℕ):ℝ)*y ≤ 0.55 := by
    apply ray_scale (by norm_num)
    have t : 10000*(↑(19*n:ℕ):ℝ) ≤ 3025*(3*(k:ℝ)+1) := by
      exact_mod_cast (show 10000*(19*n) ≤ 3025*(3*k+1) by unfold k; omega)
    linarith
  have sm := Fast.aggregate (n:=19*n) (S:=S) (by omega) (by omega) 0
    (show 0 ≤ y by unfold y; positivity) ry
  apply le_trans _ (sm.trans (show Fast.mass 0 0.55 ≤ 0.684 by norm_num [Fast.mass,quad]))
  let F (p : Nat.Primes) (w : Draw X T) := vec (PF p)
      (corners (signal w.1) (place ht w.2.1 w.2.2)) ∈ topSpan (PF p) A C
  apply (pr_union S F (fun _ x => x)).trans
  apply sum_le_sum
  intro p _
  rw [pr,avg_prod,expect_comm]
  apply expect_le univ_nonempty
  intro w _
  exact projected_bound (a:=4096) (k:=k) p h.dist.1 fr al (unpack (place ht w.1 w.2))
    (by omega : 0 < n/96) (by unfold firstWidth;omega) (by unfold k;omega)

set_option maxHeartbeats 600000 in
theorem one_corner (hn : 65536 ≤ n) (h : Tame A n 1) (hi : 20*Fintype.card X ≤ 21*n)
    (ht : 8*(Fintype.card X+2) ≤ T) (ub : T ≤ 9*n) :
    ∃ (C : Matrix X Bool ℤ) (x : X → ℤ) (w : Bool → Fin T),
      (∀ i j, |C i j| ≤ 40) ∧ (∀ i, |x i| ≤ 2048) ∧ (w true).val < 32 ∧
      let B := (BD.start A C).updateRow (Sum.inr true) (corners x w)
      PrimitiveAt B (Sum.inr false) ∧ |A.det| ≤ |cof B (Sum.inr false) (Sum.inr false)| := by
  obtain ⟨C,c,fr,al,hc⟩ := protected_columns (by omega) h hi
  let S := divisors A.det ∪ below T
  have sm : 25*S.card ≤ 246*n := by
    have e : (below T).card ≤ T := by
      rw [below,card_subtype]
      apply (card_filter_le _ _).trans
      rw [Nat.card_Ico]; omega
    have t := tame_count (by omega) h hi
    have := card_union_le (divisors A.det) (below T)
    unfold S; omega
  have large := h.low
  have st : 32 ≤ T := by omega
  let pickW (w : Draw X T) := place st w.2.1 w.2.2
  let early (w : Draw X T) := ∃ p ∈ S, vec (PF p) (corners (signal w.1) (pickW w)) ∈
    topSpan (PF p) A C
  let lateP (w : Draw X T) := newPrime A C (signal w.1) (pickW w)
  let tiny (w : Draw X T) := |sampleMinor A C (signal w.1) true (pickW w)| < |A.det|
  have p1 : pr early ≤ 0.684 := low_arm hn h fr al sm st
  have p2 : pr lateP ≤ 1/4 := by
    rw [pr,avg_prod]
    apply expect_le univ_nonempty
    intro w _
    rw [avg_prod]
    apply expect_le univ_nonempty
    intro i _
    have e (j : Fin T) : pickW (w,i,j) =
        Function.update (fun _ => i.castLE st) false j := by
      ext t;cases t <;> simp [pickW,place]
    unfold lateP
    simp only [e]
    exact late_arm A C (signal w) _ ht (by omega) h.binary c (fun i => digit_limits (w i))
  have p3 : pr tiny ≤ 2/(↑(32:ℕ):ℝ) := by
    rw [pr,avg_prod]
    apply expect_le univ_nonempty
    intro w _
    rw [avg_prod,expect_comm]
    apply expect_le univ_nonempty
    intro j _
    have e (i : Fin 32) : pickW (w,i,j) =
        Function.update (fun _ => j) true (i.castLE st) := by
      ext t;cases t <;> simp [pickW,place]
    unfold tiny
    simp only [e]
    exact tiny_arm A C (signal w) st _
  have u : pr (fun w => early w ∨ lateP w ∨ tiny w) < 1 := by
    apply lt_of_le_of_lt ((pr_or _ _).trans
      (add_le_add p1 ((pr_or _ _).trans (add_le_add p2 p3))))
    norm_num
  obtain ⟨z,ok⟩ := pr_exists u
  let w := pickW z
  let x := signal z.1
  have r : |A.det| ≤ |sampleMinor A C x true w| := le_of_not_gt (fun e => ok (.inr (.inr e)))
  have good (p : Nat.Primes) : vec (PF p) (corners x w) ∉ topSpan (PF p) A C := by
    intro hp
    have ns : p ∉ S := fun e => ok (.inl ⟨p,e,hp⟩)
    have sm : T < p.val := lt_of_not_ge (fun e => ns (mem_union_right _ (mem_below.mpr e)))
    have nz : sampleMinor A C x true w ≠ 0 := by
      intro e;rw [e,abs_zero] at r;exact h.nz (abs_nonpos_iff.mp r)
    have both0 (i : Bool) : (sampleMinor A C x i w : PF p) = 0 :=
      dependent_row (top_right _) _ hp
    exact ok (.inr (.inl ⟨p,mem_filter.mpr ⟨(mem_divisors nz).mpr (both0 _),sm⟩,
      fun a => ns (mem_union_left _ ((mem_divisors h.nz).mpr a)),both0 _⟩))
  let B := (BD.start A C).updateRow (Sum.inr true) (corners x w)
  have e : insert (Sum.inr true) (topSet X Bool) = univ.erase (Sum.inr false) := by
    ext (i|i)
    · simp
    cases i <;> simp
  have primitive := grow_primitive hc (top_right true) _ good
  rw [e] at primitive
  have row : B (Sum.inr false) = pick (Sum.inr false) :=
    (updateRow_ne (by simp)).trans (start_bot C _ (bot_right _))
  refine ⟨C,x,w,c,fun i => digit_limits (z.1 i),z.2.1.isLt,primitive_iff_completion.mp primitive,?_⟩
  change _ ≤ |cof B _ _|
  rw [cof,←row,updateRow_eq_self]
  exact r

end
end BD.Optim
