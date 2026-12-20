import Constants.TaxChoice

/-! A preparatory square controlling the whole reciprocal sum.
There is no independence assumption on the new divisor primes. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
open Fast Flex
variable {q : Nat.Primes}

lemma leftovers (hn : 2^26 ≤ n) {S V : Finset Nat.Primes} (s : S.card ≤ n)
    (win : below (n^2) ⊆ V) :
    ∑ p ∈ S \ V, invp p ≤ 0.005 := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have f (p) (hp : p ∈ S \ V) : invp p ≤ 1/(n:ℝ)^2 := by
    have d : n^2 < p.val := lt_of_not_ge (fun e => (mem_sdiff.mp hp).2 (win (mem_below.mpr e)))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast d.le)
  apply (sum_le_sum f).trans
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have l : (↑(S \ V).card:ℝ) ≤ n := by exact_mod_cast ((card_le_card sdiff_subset).trans s)
  have : (200:ℝ) ≤ n := by exact_mod_cast (show 200 ≤ n by omega)
  nlinarith only [l,mul_le_mul_of_nonneg_right this pn.le]

lemma prepare_tail {w : Sample X} {i : Fin 256} (hn : 2^26 ≤ n)
    (clean : safe A n w) (cost : ∑ p ∈ watch A n, tax A n p w i ≤ 0.97)
    {Y : Type} [Fintype Y] [DecidableEq Y] {B : Matrix Y Y ℤ} {f : X ⊕ Unit → Y}
    (tr : Transport (block A w i) B f) (sz : 20*Fintype.card Y ≤ 21*n)
    (b : Binary B) (nz : B.det ≠ 0) : ∑ p ∈ divisors B.det, invp p ≤ 0.975 := by
  let S := divisors B.det
  let V := watch A n
  have cnt : S.card ≤ n := by have := divisor_half b;unfold S;omega
  have low : ∑ p ∈ S ∩ V, invp p ≤ 0.97 := by
    apply le_trans _ cost
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S ∩ V ⊆ V from inter_subset_right) (fun _ _ _ => tax_nn A n _ w i))
    apply sum_le_sum;intro p hp
    have active := (missing_prime _ (mem_inter.mp hp).1 nz).trans_le (tr.defect p)
    unfold tax;rw [if_pos clean,fee];split
    · exact (invp_half p).trans (by norm_num)
    rw [flag_of _ active,mul_one]
  have cut : S \ (S ∩ V) = S \ V := by ext;simp
  change ∑ p ∈ S, invp p ≤ _
  rw [←sum_sdiff (inter_subset_left : S ∩ V ⊆ S),cut,add_comm]
  exact (add_le_add low (leftovers hn cnt (show below (n^2) ⊆ V from subset_union_right))).trans
    (by norm_num)

theorem prepare (hn : 2^26 ≤ n) (hi : 20*(Fintype.card X+15) ≤ 21*n) (s : Fast.Sound A n 1) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fast.Sound B n 1 ∧ Fintype.card Y ≤ Fintype.card X + 15 ∧ |A.det| ≤ |B.det| ∧
        ∑ p ∈ divisors B.det, invp p ≤ 0.975 := by
  obtain ⟨w,i,pair,big,cost⟩ := choose_pair hn (by omega) s
  have small (v : Seeds X 64) (j : X) : |signal v j| ≤ (↑(32:ℕ):ℤ) := digit_limits (v j)
  have hz : |(i.val:ℤ)| ≤ 2*(↑(32:ℕ):ℤ)*32 := by rw [abs_of_nonneg (by positivity)];omega
  obtain ⟨Y,fy,dy,B,f,lo,sz,b,tr⟩ :=
    issue_pair s.binary stage7 (by decide) (small w.1) (small w.2) hz
  change Transport (block A w i) B f at tr
  rw [Fintype.card_sum,Fintype.card_unit] at lo sz
  rw [←tr.det] at big
  have nz : B.det ≠ 0 := abs_pos.mp ((abs_pos.mpr s.nz).trans_le big)
  have st : Strong (block A w i) (protectedWidth n) := by
    refine ⟨robust_extend s.dist.1 pair.1 _ _,?_⟩
    unfold block;rw [transpose_extend];exact robust_extend s.dist.2 pair.2 _ _
  have df : deficiency (block A w i) 1 := by
    intro p
    have up : defect (block A w i) p ≤ defect A p + 1 := defect_adjoin _ _ _ _ _
    by_contra! h
    have mem : p ∈ watch A n := mem_union_left _ ((mem_divisors s.nz).mpr
      (defect_positive.mp (by omega)))
    have e := (single_le_sum (f:=fun p => tax A n p w i)
      (fun p _ => tax_nn A n p w i) mem).trans cost
    rw [tax,if_pos pair.1,fee,if_pos (show 2 ≤ defect (block A w i) p from h)] at e
    norm_num at e
  exact ⟨Y,fy,dy,B,⟨s.low.trans (by omega),b,nz,tr.strong st,fun p => (tr.defect p).trans (df p)⟩,
    by omega,big,prepare_tail hn pair.1 cost tr (by omega) b nz⟩

end
end BD.Optim.Duplex
