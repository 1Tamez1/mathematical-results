import Constants.FastTier

/-! Selecting one paired border, while preserving all required distances. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma fresh_bits (hn : 65536 ≤ n) (lo : n ≤ Fintype.card X)
    (ha : 0 < a) (ht : a ≤ 512) (b : Binary A) :
    pr (fun w : Seeds X a => ¬Fresh A (protectedWidth n) (signal w)) ≤ 1/4096 :=
  fresh_bound (by omega : 8192 ≤ Fintype.card X) (by omega : 32*(n/32) ≤ Fintype.card X) ha
    (by have := Nat.lt_two_pow_self (n:=Fintype.card X); omega) (fun i j => digit_bound (b i j) _)

theorem select_border {e : ℕ} (hn : 65536 ≤ n) (lo : n ≤ Fintype.card X)
    (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) (nz : A.det ≠ 0)
    (strong : Strong A (protectedWidth n))
    (ha : 0 < a) (ht : a ≤ 512) (band : Band n a e) :
    ∃ u v : Seeds X a, ∀ z : ℤ,
      Strong (adjoin A (signal u) (signal v) z) (protectedWidth n) ∧
      ∀ p : Nat.Primes, defect (adjoin A (signal u) (signal v) z) p ≤ e+1 ∨
        defect (adjoin A (signal u) (signal v) z) p + 1 ≤ defect A p := by
  obtain ⟨h,k,T,ph,room,ev,pt,sz,hm⟩ := band
  let V := divisors A.det
  let S := V.filter fun p => e+2 ≤ defect A p
  let U := V.filter fun p => e+1 = defect A p
  let r (p) := invp p+1/√(3*k+1:ℝ)
  let f (p) := (r p)^(e+2)
  have nn (p) : 0 ≤ r p := add_nonneg (invp_pos _).le (by positivity)
  have nf (p) : 0 ≤ f p := pow_nonneg (nn _) _
  have pay : (∑ p ∈ S, f p) + ∑ p ∈ U, f p ≤ 0.74 := by
    have d : Disjoint S U := disjoint_left.mpr fun p hp hq => by
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      omega
    rw [←sum_union d]
    apply (sum_le_sum_of_subset_of_nonneg
      (show S ∪ U ⊆ V from union_subset (filter_subset _ _) (filter_subset _ _))
        (fun p _ _ => nf p)).trans
    apply band_cost hn _ pt sz e hm
    have := Flex.divisor_half b
    unfold V; omega
  have down (p) (hp : p ∈ S) : pr (loses (a:=a) A p) ≤ f p :=
    robust_hit strong.1 p (mem_filter.mp hp).2 (by omega) ph room ev
  have down' (p) (hp : p ∈ S) : pr (loses (a:=a) Aᵀ p) ≤ f p :=
    robust_hit strong.2 p (by rw [defect_transpose]; exact (mem_filter.mp hp).2)
      (by omega) ph room ev
  have both (p) (hp : p ∈ U) :
      pr (loses (a:=a) A p) * pr (loses (a:=a) Aᵀ p) ≤ f p := by
    have t : e+1 ≤ defect A p := (mem_filter.mp hp).2.le
    have t' : e+1 ≤ defect Aᵀ p := by rw [defect_transpose]; exact t
    have room' : h*(e+1) ≤ protectedWidth n :=
      (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans room
    have lf := robust_hit strong.1 p t (by omega) ph room' ev
    have rt := robust_hit strong.2 p t' (by omega) ph room' ev
    apply (mul_le_mul lf rt (pr_nn _) (pow_nonneg (nn p) _)).trans
    rw [←pow_add]
    apply pow_le_pow_of_le_one (nn p) _ (by omega : e+2 ≤ e+1+(e+1))
    have pk : (1:ℝ) ≤ k := by
      have := Nat.mul_pos ha ph
      exact_mod_cast (show 1 ≤ k by omega)
    have l : 2 ≤ √(3*k+1:ℝ) := by
      apply le_sqrt (by norm_num) (by positivity) |>.mpr
      linarith
    unfold r
    linarith only [invp_half p,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) l]
  obtain ⟨u,v,fu,fv,hs,hu⟩ := pair_choice nf pay _ _ (loses A) (loses Aᵀ)
    (fresh_bits hn lo ha ht (A:=Aᵀ) (fun i j => b j i)) (fresh_bits hn lo ha ht b)
    down down' both
  refine ⟨u,v,fun z => ⟨⟨robust_extend strong.1 fv _ _,?_⟩,?_⟩⟩
  · rw [transpose_extend]; exact robust_extend strong.2 fu _ _
  intro p
  have mem (pos : 0 < defect A p) : p ∈ V := (mem_divisors nz).mpr (defect_positive.mp pos)
  rcases lt_trichotomy (defect A p) (e+1) with lt|eq|gt
  · exact Or.inl ((defect_adjoin _ _ _ _ _).trans (by omega))
  · exact Or.inl ((defect_either _ _ _ _ _ (hu _ (mem_filter.mpr
      ⟨mem (by omega),eq.symm⟩))).trans eq.le)
  obtain ⟨x,y⟩ := hs p (mem_filter.mpr ⟨mem (by omega),gt⟩)
  exact Or.inr (defect_adjoin_two _ _ _ _ p x y)

end
end BD.Optim.Fast
