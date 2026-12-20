import Constants.Fresh

/-! A linear prime budget from a determinant bound. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma prime_scale {i : ℕ} (hn : 4096 ≤ n) (hi : n ≤ 8*i) : n^3 ≤ i^4 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^4 by decide)
  apply (Nat.mul_le_mul_right (n^3) (show 8^4 ≤ n from hn)).trans
  rw [←pow_succ',←mul_pow]
  exact Nat.pow_le_pow_left hi _

theorem divisor_budget {z : ℤ} {k : ℕ} (hn : 4096 ≤ n)
    (bound : z.natAbs^2 ≤ n^(k*n)) :
    24*(divisors z).card ≤ (3+16*k)*n := by
  apply le_trans (Nat.mul_le_mul_left _ (divisors_card _))
  by_cases hn' : z.natAbs = 0
  · simp [hn']
  let F := z.natAbs.primeFactors
  let L := F.filter fun i => ¬i ≤ n/8
  have sm : (F.filter fun i => i ≤ n/8).card ≤ n/8 := by
    apply le_trans (b:=(Icc 1 (n/8)).card)
    · apply card_le_card
      intro i hi
      have t := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors t.1).one_le,t.2⟩
    simp
  have sub : L ⊆ F := filter_subset _ _
  have pr : ∏ i ∈ L, i ≤ z.natAbs :=
    (prod_le_prod_of_subset_of_one_le' sub (fun i hi _ =>
      (Nat.prime_of_mem_primeFactors hi).one_le)).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn') (Nat.prod_primeFactors_dvd _))
  have large : 3*L.card ≤ 2*(k*n) := by
    apply (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp
    rw [pow_mul,mul_comm 2,pow_mul n (k*n)]
    apply le_trans _ (Nat.pow_le_pow_left bound 2)
    rw [←pow_mul z.natAbs,show 2*2=4 by decide]
    apply le_trans _ (Nat.pow_le_pow_left pr 4)
    rw [←prod_pow]
    rw [←prod_const]
    apply prod_le_prod'
    intro i hi
    have := (mem_filter.mp hi).2
    exact prime_scale hn (by omega)
  have both : (F.filter fun i => i ≤ n/8).card + L.card = z.natAbs.primeFactors.card :=
    filter_card_add_filter_neg_card_eq_card _
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

lemma binary_M (b : Binary A) : A.det.natAbs ≤ M (Fintype.card X) := by
  let e := Fintype.equivFin X
  have f : Binary (A.reindex e e) := fun i j => b _ _
  simpa only [det_reindex_self] using le_M f

lemma binary_divisors (b : Binary A) (hn : 4096 ≤ Fintype.card X) :
    24*(divisors A.det).card ≤ 19*Fintype.card X := by
  apply divisor_budget (k:=1) hn
  rw [one_mul]
  exact (Nat.pow_le_pow_left (binary_M b) _).trans (M_squared _)

end
end BD.Optim
