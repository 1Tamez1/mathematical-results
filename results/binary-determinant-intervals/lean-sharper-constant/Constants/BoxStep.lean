import Constants.Tariff

/-! A support-free reduction step. A line with alphabet T uses
either ordinary bits or a signed bank for height floor(T/2). -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

def Usable (T L : ℕ) := T = 2 ∨ Codec (T/2) L

lemma box_label {x y : X → Fin T} {z : ℤ} (b : Binary A)
    (code : Usable T L) (bit : Bit z) :
    Labeled (adjoin A (lineBox x) (lineBox y) z) (toll X L) (toll X L) := by
  have g (a : Fin T) (ne : ¬Bit (digitAt a)) : Fits L (digitAt a) := by
    rcases code with rfl|u
    · exact (ne (digitAt_bits a)).elim
    exact ⟨_,u,digitAt_bound _⟩
  rintro (i|i) (j|j) ne
  · exact (ne (b _ _)).elim
  · exact Or.inr (g (y _) ne)
  · exact Or.inl (g (x _) ne)
  exact (ne bit).elim

lemma box_pair (b : Binary A) (nz : A.det ≠ 0) (pt : 1 ≤ T)
    (ok : Allowed n T (e+2) 74) (size : Fintype.card X ≤ n) (le : e+2 ≤ d) :
    ∃ x y : X → Fin T, ∀ z, ∀ p : Nat.Primes, defect (adjoin A (lineBox x) (lineBox y) z) p ≤ d-1 ∨
      defect (adjoin A (lineBox x) (lineBox y) z) p + 1 ≤ defect A p := by
  haveI : NeZero T := ⟨by omega⟩
  let V := divisors A.det
  let S := V.filter fun p => d ≤ defect A p
  let U := V.filter fun p => d-1 = defect A p
  let f (p : Nat.Primes) := risk T p.val ^ d
  have nf (p) : 0 ≤ f p := pow_nonneg (risk_nonneg _ _) _
  have pay : (∑ p ∈ S, f p) + ∑ p ∈ U, f p ≤ 0.74 := by
    have q : Disjoint S U := disjoint_left.mpr fun p hp hq => by
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      omega
    rw [←sum_union q]
    apply (sum_le_sum_of_subset_of_nonneg
      (show S ∪ U ⊆ V from union_subset (filter_subset _ _) (filter_subset _ _))
        (fun p _ _ => nf p)).trans
    exact (ok.high V ((divisor_half b).trans size) le).trans (by norm_num)
  have down (p) (hp : p ∈ S) : pr (clash T A p) ≤ f p :=
    clash_bound p (mem_filter.mp hp).2
  have down' (p) (hp : p ∈ S) : pr (clash T Aᵀ p) ≤ f p :=
    clash_bound p (by rw [defect_transpose];exact (mem_filter.mp hp).2)
  have both (p) (hp : p ∈ U) :
      pr (clash T A p) * pr (clash T Aᵀ p) ≤ f p := by
    have t : d-1 ≤ defect A p := (mem_filter.mp hp).2.le
    have t' : d-1 ≤ defect Aᵀ p := by rw [defect_transpose];exact t
    apply (mul_le_mul (clash_bound p t) (clash_bound p t') (pr_nn _)
      (pow_nonneg (risk_nonneg T _) _)).trans
    rw [←pow_add]
    exact pow_le_pow_of_le_one (risk_nonneg _ _) (risk_le p) (by omega)
  have trivial : pr (fun _ : X → Fin T => ¬True) ≤ 1/4096 := by
    rw [pr_false (by simp)];norm_num
  obtain ⟨u,v,_,_,hs,hu⟩ := pair_choice nf pay (fun _ => True) (fun _ => True)
    (clash T A) (clash T Aᵀ) trivial trivial down down' both
  refine ⟨u,v,fun z p => ?_⟩
  have mem (pos : 0 < defect A p) : p ∈ V := (mem_divisors nz).mpr (defect_positive.mp pos)
  rcases lt_trichotomy (defect A p) (d-1) with lt|eq|gt
  · exact Or.inl ((defect_adjoin _ _ _ _ _).trans (by omega))
  · exact Or.inl ((defect_either _ _ _ _ _ (hu _ (mem_filter.mpr
      ⟨mem (by omega),eq.symm⟩))).trans eq.le)
  obtain ⟨x,y⟩ := hs p (mem_filter.mpr ⟨mem (by omega),by omega⟩)
  exact Or.inr (defect_adjoin_two _ _ _ _ p x y)

theorem box_step (b : Binary A) (nz : A.det ≠ 0) (df : deficiency A d)
    (pt : 1 ≤ T) (ok : Allowed n T (e+2) 74) (size : Fintype.card X ≤ n)
    (le : e+2 ≤ d) (code : Usable T L) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Binary B ∧ B.det ≠ 0 ∧ deficiency B (d-1) ∧
        Fintype.card Y ≤ Fintype.card X + 1 + 2*L ∧ |A.det| ≤ 2*|B.det| := by
  obtain ⟨x,y,good⟩ := box_pair b nz pt ok size le
  obtain ⟨z,bit,t⟩ := choose_corner A (lineBox x) (lineBox y)
  obtain ⟨Y,fi,de,B,f,_,sz,bb,tr⟩ := encode (box_label (x:=x) (y:=y) b code bit)
  rw [←tr.det] at t
  rw [Fintype.card_sum,Fintype.card_unit,toll_cost] at sz
  refine ⟨Y,fi,de,B,bb,?_,?_,sz,t⟩
  · intro hn;rw [hn,abs_zero,mul_zero] at t;exact nz (abs_nonpos_iff.mp t)
  intro p
  apply (tr.defect p).trans
  have := df p
  rcases good z p with g|g <;> omega

end
end BD.Optim.Flex
