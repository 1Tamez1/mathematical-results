import Constants.ScreenPrice

/-! The last reduction uses two four-position banks and 24 corner choices. -/
namespace BD.Optim.Sieve
open Real Matrix Module Finset Submodule Presentation.DetRange Fast Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def err (m : ℕ) := 1/√(3*↑(4*m:ℕ)+1:ℝ)

lemma first_err (hn : 65536 ≤ n) : √(n:ℝ)*err (n/32) ≤ 1.65 := by
  unfold err
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  have l : (10000:ℝ)*n ≤ 27225*(3*↑(4*(n/32):ℕ)+1:ℝ) := by
    exact_mod_cast (show 10000*n ≤ 27225*(3*(4*(n/32))+1) by omega)
  linarith

lemma second_err (hn : 65536 ≤ n) : √(n:ℝ)*err (n/64) ≤ 2.33 := by
  unfold err
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  have l : (10000:ℝ)*n ≤ 54289*(3*↑(4*(n/64):ℕ)+1:ℝ) := by
    exact_mod_cast (show 10000*n ≤ 54289*(3*(4*(n/64))+1) by omega)
  linarith

theorem finish (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n)
    (s : Sound A n 2) (limit : (remaining A).card ≤ 64) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 1 ∧ Fintype.card Y ≤ Fintype.card X + 9 ∧ 8*|A.det| ≤ |B.det| := by
  let V := divisors A.det
  let S := remaining A
  let U := V.filter (fun p => 1 = defect A p)
  have both : Disjoint S U := disjoint_left.mpr fun p hp hq => by
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega
  have cap : 40*(S ∪ U).card ≤ 21*n := by
    have e : S ∪ U ⊆ divisors A.det := union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card e
    have := divisor_half s.binary;omega
  let x := err (n/32)
  let y := err (n/64)
  have px : 0 ≤ x := by unfold x err;positivity
  have py : 0 ≤ y := by unfold y err;positivity
  let f (p) := (invp p+y)^2
  let g (p : Nat.Primes) := (invp p+x)^2*risk 24 p.val
  have gp (p) : 0 ≤ g p := mul_nonneg (sq_nonneg _) (risk_nonneg _ _)
  have cost : (∑ p ∈ S, f p)+2*∑ p ∈ U, g p ≤ 0.85 :=
    pay hn both limit cap px py (first_err hn) (second_err hn)
  have down (p) (hp : p ∈ S) : pr (loses (a:=8) A p) ≤ f p :=
    robust_hit s.dist.1 p (mem_filter.mp hp).2 (by decide) (by omega : 0 < n/64)
      (by unfold protectedWidth;omega) (by omega)
  have down' (p) (hp : p ∈ S) : pr (loses (a:=8) Aᵀ p) ≤ f p :=
    robust_hit s.dist.2 p (by rw [defect_transpose];exact (mem_filter.mp hp).2)
      (by decide) (by omega : 0 < n/64) (by unfold protectedWidth;omega) (by omega)
  choose z sc pos using fun u v : Seeds X 8 =>
    free_sign A.det (adjoin A (signal u) (signal v) 0).det 3 24
  let B (p) (u v : Seeds X 8) (i : Fin 24) :=
    defect A p < defect (adjoin A (signal u) (signal v) (z u v i)) p
  have miss (p) (hp : p ∈ U) : (𝔼 w : Pairing X 8, pr (B p w.1 w.2)) ≤ g p := by
    apply (price_u (p:=p) sc).trans
    have d : 1 ≤ defect A p := (mem_filter.mp hp).2.le
    have d' : 1 ≤ defect Aᵀ p := by rw [defect_transpose]; exact d
    have le : pr (loses (a:=8) A p) ≤ invp p+x := by
      rw [←pow_one (invp p+x)]
      exact robust_hit s.dist.1 p d (by decide) (by omega : 0 < n/32)
        (by unfold protectedWidth;omega) (by omega)
    have le' : pr (loses (a:=8) Aᵀ p) ≤ invp p+x := by
      rw [←pow_one (invp p+x)]
      exact robust_hit s.dist.2 p d' (by decide) (by omega : 0 < n/32)
        (by unfold protectedWidth;omega) (by omega)
    unfold g;rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul le le' (pr_nn _) ((pr_nn _).trans le))
      (risk_nonneg _ _)
  obtain ⟨u,v,i,fu,fv,hit,safe⟩ :=
    screen_pair gp cost _ _ (loses A) (loses Aᵀ) B
      (Fast.fresh_bits hn s.low (by decide : 0 < 8) (by decide) (A:=Aᵀ) (fun i j => s.binary j i))
      (Fast.fresh_bits hn s.low (by decide : 0 < 8) (by decide) s.binary) down down' miss
  let N := adjoin A (signal u) (signal v) (z u v i)
  have strong : Strong N (protectedWidth n) := by
    refine ⟨robust_extend s.dist.1 fv _ _,?_⟩
    unfold N;rw [transpose_extend];exact robust_extend s.dist.2 fu _ _
  have small (w : Seeds X 8) (j : X) : |signal w j| ≤ (↑(4:ℕ):ℤ) := digit_limits (w j)
  have hz : |z u v i| ≤ 2*(↑(4:ℕ):ℤ)*4 := by have := (pos u v i).1;norm_num at this ⊢;omega
  obtain ⟨Y,fi,de,C,t,lo,sz,b,tr⟩ := issue_pair s.binary stage4 (by decide) (small u) (small v) hz
  have det : 8*|A.det| ≤ |C.det| := by rw [tr.det,big_corner];exact (pos u v i).2
  rw [Fintype.card_sum,Fintype.card_unit] at lo sz
  refine ⟨Y,fi,de,C,⟨s.low.trans (by omega),b,?_,tr.strong strong,?_⟩,by omega,det⟩
  · have := abs_pos.mpr s.nz
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) det)
  intro p
  apply (tr.defect p).trans
  have up := s.defic p
  have mem (h : 0 < defect A p) : p ∈ V := (mem_divisors s.nz).mpr (defect_positive.mp h)
  rcases lt_trichotomy (defect A p) 1 with lt|eq|gt
  · exact (defect_adjoin _ _ _ _ p).trans (by omega)
  · exact (le_of_not_gt (safe p (mem_filter.mpr ⟨mem (by omega),eq.symm⟩))).trans eq.le
  obtain ⟨lx,ly⟩ := hit p (mem_filter.mpr ⟨mem (by omega),gt⟩)
  have := defect_adjoin_two A (signal u) (signal v) (z u v i) p lx ly
  omega

end
end BD.Optim.Sieve
