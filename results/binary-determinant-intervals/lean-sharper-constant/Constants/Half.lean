import Constants.Boxes

/-! Any nonzero binary determinant of order N has at most floor(N/2)
distinct prime divisors. No asymptotic prime number estimates. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

lemma successor_power (d : ℕ) (h : 0 < d) : (d+1)^d ≤ 3*d^d := by
  have p : 0 < (d:ℝ) := by exact_mod_cast h
  have ex := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(d:ℝ)+1) (add_one_le_exp _) d
  rw [← exp_nat_mul,mul_one_div,div_self p.ne'] at ex
  have u := mul_le_mul_of_nonneg_right (ex.trans (by linarith [exp_one_lt_d9] :
    exp 1 ≤ 3)) (by positivity : 0 ≤ (d:ℝ)^d)
  rw [←mul_pow,add_mul,div_mul_cancel₀ _ p.ne',one_mul,add_comm] at u
  exact_mod_cast u

lemma largest_prime {S : Finset ℕ} {a : ℕ} (p : a.Prime)
    (ps : ∀ i ∈ S, i.Prime) (big : ∀ i ∈ S, i < a) : 2*S.card + 1 ≤ a := by
  have m : S.card ≤ (Ico 1 ((a+1)/2)).card := by
    apply card_le_card_of_injOn (fun i => (i+1)/2)
    · intro i hi
      have := (ps i hi).two_le
      have := big i hi
      have := p.eq_two_or_odd
      change (i+1)/2 ∈ Ico 1 ((a+1)/2)
      apply mem_Ico.mpr
      omega
    intro i hi j hj e
    change (i+1)/2 = (j+1)/2 at e
    have := (ps i hi).two_le
    have := (ps i hi).eq_two_or_odd
    have := (ps j hj).two_le
    have := (ps j hj).eq_two_or_odd
    omega
  rw [Nat.card_Ico] at m
  have := p.two_le;omega

lemma primorial (S : Finset ℕ) (non : S.Nonempty) (prime : ∀ i ∈ S, i.Prime) :
    2*S.card^S.card < 2^S.card * ∏ i ∈ S, i := by
  induction S using Finset.induction_on_max with
  | h0 => simp at non
  | step a S big ih =>
    have p := prime a (mem_insert_self _ _)
    have ps : ∀ i ∈ S, Nat.Prime i := fun i hi => prime i (mem_insert_of_mem hi)
    have na : a ∉ S := fun ha => (big a ha).false
    rw [card_insert_of_notMem na,prod_insert na]
    rcases S.eq_empty_or_nonempty with emp|ne
    · subst S; simp; have := p.two_le;omega
    have h := card_pos.mpr ne
    have l := largest_prime p ps big
    have gd : 3*(S.card+1) ≤ 2*a := by omega
    calc
      _ = 2*(S.card+1)^S.card*(S.card+1) := by rw [pow_succ _ S.card,mul_assoc]
      _ ≤ 2*(3*S.card^S.card)*(S.card+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (successor_power _ h))
      _ = 2*S.card^S.card*(3*(S.card+1)) := by ring
      _ < (2^S.card * ∏ i ∈ S, i)*(3*(S.card+1)) :=
        Nat.mul_lt_mul_of_pos_right (ih ne ps) (by omega)
      _ ≤ (2^S.card * ∏ i ∈ S, i)*(2*a) := Nat.mul_le_mul_left _ gd
      _ = _ := by rw [pow_succ];ring

lemma odd_bound {d : ℕ} (p : 0 < d) : 2^d * M (2*d-1) ≤ 2*d^d := by
  have v := normalized_squared (2*d-1)
  rw [Nat.sub_add_cancel (by omega),mul_comm 2 (2*d-1),pow_mul] at v
  have g : M (2*d-1) * 2^(2*d-1) ≤ (2*d)^d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul (2*d) d 2,mul_comm d 2]
    exact v
  have w := Nat.mul_le_mul_left 2 g
  rw [mul_pow] at w
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  convert w using 1
  · rw [←mul_assoc,←pow_add,show d+d=2*d-1+1 by omega,pow_succ];ring
  ring

theorem divisor_half (b : Binary A) : 2*(divisors A.det).card ≤ Fintype.card X := by
  by_contra! no
  let S := A.det.natAbs.primeFactors
  have count : (divisors A.det).card ≤ S.card := divisors_card _
  have lt : Fintype.card X ≤ 2*S.card-1 := by omega
  have pos : 0 < S.card := by omega
  have nz : A.det.natAbs ≠ 0 := by
    intro eq;unfold S at pos;simp [eq] at pos
  have pr := primorial S (card_pos.mp pos) (fun _ hi => Nat.prime_of_mem_primeFactors hi)
  have size : ∏ i ∈ S, i ≤ M (2*S.card-1) :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.prod_primeFactors_dvd _)).trans
      ((binary_M b).trans (M_mono lt))
  exact pr.not_ge ((Nat.mul_le_mul_left _ size).trans (odd_bound pos))

end
end BD.Optim.Flex
