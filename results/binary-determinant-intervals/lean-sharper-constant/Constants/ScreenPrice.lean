import Constants.ScreenPair

/-! A short corner alphabet is enough after the pruning step. -/
namespace BD.Optim.Sieve
open Real Matrix Module Finset Submodule Presentation.DetRange Fast Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

variable {S U : Finset Nat.Primes} {x y : ℝ}

lemma few_terms (S : Finset Nat.Primes) : (S.filter (fun p => p.val < 24)).card ≤ 24 := by
  apply le_trans _ (card_range 24).le
  exact card_le_card_of_injOn Subtype.val
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
    (fun _ _ _ _ h => Subtype.ext h)

lemma cost_u (U : Finset Nat.Primes) (x : ℝ) (px : 0 ≤ x) :
    2*(∑ p ∈ U, (invp p+x)^2*risk 24 p.val) ≤
      (∑ p ∈ U, (invp p^2 + 2*x*invp p)) + (24+(U.card:ℝ)/12)*x^2 := by
  let R := U.filter (fun p => p.val < 24)
  have f : (R.card:ℝ) ≤ 24 := by exact_mod_cast few_terms U
  have cmp (p : Nat.Primes) : 2*((invp p+x)^2*risk 24 p.val) ≤
      invp p^2 + 2*x*invp p + (flag (p.val < 24)*x^2 + x^2/12) := by
    have d := invp_pos p
    by_cases h : p.val < 24
    · have low : (hits 24 p.val:ℝ) ≤ 12 := by
        have hle : 23/p.val ≤ 23/2 := Nat.div_le_div_left p.property.two_le (by decide)
        exact_mod_cast (show hits 24 p.val ≤ 12 by unfold hits;norm_num;omega)
      have val : risk 24 p.val ≤ 1/2 := by unfold risk;push_cast;linarith
      rw [flag_of _ h]
      nlinarith only [mul_le_mul_of_nonneg_left val (sq_nonneg (invp p+x)),sq_nonneg x]
    have val : risk 24 p.val = 1/24 := by
      unfold risk hits
      rw [Nat.div_eq_of_lt (by omega : 24-1 < p.val)];norm_num
    rw [flag_not _ h,val]
    nlinarith only [sq_nonneg (invp p),mul_nonneg px d.le]
  rw [mul_sum]
  apply (sum_le_sum (s:=U) (fun p _ => cmp p)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul]
  have eq : ∑ p ∈ U, flag (p.val < 24) = (R.card:ℝ) := by
    calc
      _ = ∑ _p ∈ R, (1:ℝ) := by
        unfold R;rw [sum_filter]
        apply sum_congr rfl;intro p _;by_cases hp : p.val < 24 <;> simp [flag,hp]
      _ = _ := by simp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg x)]

lemma pay (hn : 65536 ≤ n) (dis : Disjoint S U) (cap : S.card ≤ 64)
    (total : 40*(S ∪ U).card ≤ 21*n) (px : 0 ≤ x) (py : 0 ≤ y)
    (sx : √(n:ℝ)*x ≤ 1.65) (sy : √(n:ℝ)*y ≤ 2.33) :
    ∑ p ∈ S, (invp p+y)^2 + 2*(∑ p ∈ U, (invp p+x)^2*risk 24 p.val) ≤ 0.85 := by
  let V := S ∪ U
  let a := max x y
  have pa : 0 ≤ a := px.trans (le_max_left _ _)
  have high : √(n:ℝ)*a ≤ 2.33 := by
    unfold a;rw [mul_max_of_nonneg _ _ (sqrt_nonneg _)];exact max_le (by linarith) sy
  have cv : V.card ≤ n := by unfold V;omega
  have inv := (harmonic_bound (by omega : 8192 ≤ n) V cv).trans (Fast.harmonic_scale hn)
  have e : ∑ p ∈ V, (invp p^2 + 2*a*invp p) ≤ 0.696 := by
    rw [sum_add_distrib,←mul_sum]
    linarith only [mul_le_mul_of_nonneg_left inv pa,high,prime_squares V]
  have bt : (S.card:ℝ) ≤ 64 := by exact_mod_cast cap
  have cut := card_le_card (show U ⊆ S ∪ U from subset_union_right)
  have bz : (U.card:ℝ) ≤ 0.525*n := by
    have h : 40*(U.card:ℝ) ≤ 21*n := by exact_mod_cast (show 40*U.card ≤ 21*n by omega)
    linarith
  have sqx := pow_le_pow_left₀ (by positivity) sx 2
  have sqa := pow_le_pow_left₀ (by positivity) high 2
  rw [mul_pow,sq_sqrt (by positivity)] at sqx sqa
  have tiny : 65536*a^2 ≤ 2.33^2 := (mul_le_mul_of_nonneg_right
    (show (65536:ℝ) ≤ n by exact_mod_cast hn) (sq_nonneg _)).trans sqa
  have side : (S.card:ℝ)*y^2 + (24+(U.card:ℝ)/12)*x^2 ≤ 0.13 := by
    have xle : x ≤ a := le_max_left _ _
    have yle : y ≤ a := le_max_right _ _
    linarith only [sqx,tiny,pow_le_pow_left₀ px xle 2,pow_le_pow_left₀ py yle 2,
      mul_le_mul_of_nonneg_right bt (sq_nonneg y),mul_le_mul_of_nonneg_right bz (sq_nonneg x)]
  apply le_trans (add_le_add le_rfl (cost_u U x px))
  have comp (R : Finset Nat.Primes) (z : ℝ) (hz : z ≤ a) :
      ∑ p ∈ R, (invp p^2 + 2*z*invp p) ≤ ∑ p ∈ R, (invp p^2 + 2*a*invp p) := by
    apply sum_le_sum
    intro p _
    have := invp_pos p
    gcongr
  have s : ∑ p ∈ S, (invp p+y)^2 =
      ∑ p ∈ S, (invp p^2 + 2*y*invp p) + (S.card:ℝ)*y^2 := by
    rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib]
    apply sum_congr rfl;intro _ _;ring
  unfold V at e;rw [sum_union dis] at e
  rw [s]
  linarith only [comp S y (le_max_right _ _),comp U x (le_max_left _ _),e,side]

end
end BD.Optim.Sieve
