import Constants.Weight

/-! Two estimates uniform over arbitrary finite sets of primes. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def invp (p : Nat.Primes) : ℝ := 1/p.val

lemma invp_pos (p : Nat.Primes) : 0 < invp p := by
  have hp := p.property.pos
  unfold invp; positivity

lemma invp_half (p : Nat.Primes) : invp p ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.property.two_le)

lemma prime_squares (S : Finset Nat.Primes) :
    ∑ p ∈ S, invp p ^ 2 ≤ 0.472 := by
  rw [← sum_filter_add_sum_filter_not S (fun p => p.val < 11)]
  let L := S.filter fun p => p.val < 11
  let R := S.filter fun p => ¬p.val < 11
  have sm : ∑ p ∈ L, invp p ^ 2 ≤ 0.422 := by
    let T : Finset ℕ := {2,3,5,7}
    have sub : L.image Subtype.val ⊆ T := by
      intro i hi
      obtain ⟨p,h,rfl⟩ := mem_image.mp hi
      have l := (mem_filter.mp h).2
      have z := p.property
      change p.val < 11 at l
      have u : ∀ i : Fin 11, Nat.Prime i.val → i.val ∈ ({2,3,5,7} : Finset ℕ) := by decide
      exact u ⟨p.val,l⟩ z
    unfold invp
    rw [← sum_image (s:=L) (f:=fun i : ℕ => (1/(i:ℝ))^2) Subtype.val_injective.injOn]
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    norm_num [T]
  let g (i : ℕ) : ℝ := -(1/(4*i))
  let t (i : ℕ) : ℝ := (1/(2*i+1))^2
  let e (p : Nat.Primes) := p.val/2
  have reg (p) (hp : p ∈ R) : 5 ≤ e p ∧ p.val = 2*e p + 1 := by
    have := (mem_filter.mp hp).2
    have z := p.property.eq_two_or_odd
    unfold e; omega
  have inj : Set.InjOn e ↑R := by
    intro p hp q hq he
    apply Subtype.ext
    have op := reg p hp; have oq := reg q hq
    omega
  let m := 5+(R.image e).sup id + 1
  have sub : R.image e ⊆ Ico 5 m := by
    intro i hi
    have ub : i ≤ (R.image e).sup id := le_sup (f:=id) hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨(reg p hp).1,by unfold m;omega⟩
  have r : ∑ p ∈ R, invp p^2 ≤ 1/20 := by
    calc
      _ = ∑ i ∈ R.image e, t i := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro p hp
        unfold invp t
        conv_lhs => rw [(reg p hp).2]
        push_cast; rfl
      _ ≤ ∑ i ∈ Ico 5 m, t i :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ i ∈ Ico 5 m, (g (i+1) - g i) := by
        apply sum_le_sum
        intro i hi
        have h : 0 < i := by have := (mem_Ico.mp hi).1;omega
        unfold t g
        push_cast; field_simp; linarith
      _ ≤ _ := by
        rw [sum_Ico_sub g (by unfold m;omega)]
        have hn : g m ≤ 0 := neg_nonpos.mpr (by positivity)
        have u : g 5 = -1/20 := by norm_num [g]
        linarith
  exact (add_le_add sm r).trans (by norm_num)

lemma harmonic_bound (hn : 8192 ≤ n) (S : Finset Nat.Primes) (hs : S.card ≤ n) :
    ∑ p ∈ S, invp p ≤ 1 + log (n:ℝ) := by
  rw [← sum_filter_add_sum_filter_not S (fun p => p.val > n)]
  apply add_le_add
  · apply (sum_le_card_nsmul _ _ (1/(n:ℝ)) (by
      intro p hp
      exact one_div_le_one_div_of_le (npos hn) (by exact_mod_cast (mem_filter.mp hp).2.le))).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right
      (show (↑(S.filter (fun p => p.val > n)).card:ℝ) ≤ n by
        exact_mod_cast (card_filter_le _ _).trans hs)
      (by positivity : 0 ≤ 1/(n:ℝ))).trans (by field_simp; exact le_rfl)
  let T := S.filter fun p => ¬p.val > n
  let g (i : ℕ) := log (i:ℝ)
  have sub : T.image Subtype.val ⊆ Ico 2 (n+1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨p.property.two_le,Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hp).2)⟩
  unfold invp
  rw [← sum_image (s:=T) (f:=fun i : ℕ => 1/(i:ℝ)) Subtype.val_injective.injOn]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  apply le_trans (b:=∑ i ∈ Ico 2 (n+1), (g i - g (i-1)))
  · apply sum_le_sum
    intro i hi
    have hi' := (mem_Ico.mp hi).1
    have po : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have po' : (0:ℝ) < i-1 := by
      have u : (2:ℝ) ≤ i := by exact_mod_cast hi'
      linarith
    have h := log_le_sub_one_of_pos (div_pos po' po)
    rw [log_div po'.ne' po.ne',sub_div,div_self po.ne'] at h
    unfold g
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have h := sum_Ico_sub (fun i => g (i-1)) (show 2 ≤ n+1 by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [h]; simp [g]

lemma harmonic_scale (hn : 8192 ≤ n) : 1 + log (n:ℝ) ≤ 0.114*√(n:ℝ) := by
  have hp := npos hn
  have lo : 90 ≤ √(n:ℝ) := by
    have h : (8192:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_sqrt hp.le,sqrt_nonneg (n:ℝ)]
  have l := log_le_sub_one_of_pos
    (div_pos (sqrt_pos_of_pos hp) (by norm_num : (0:ℝ)<2^7))
  rw [log_div (by positivity) (by norm_num),log_pow,log_sqrt hp.le] at l
  push_cast at l
  linarith [log_two_lt_d9]

/-- Majorize the higher powers of x by their quadratic contributions. -/
def quad (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | e+1 => (1/2+u)*quad u e + (e+2:ℝ)*u^(e+1)

lemma quad_pos {u : ℝ} (hu : 0 ≤ u) (e : ℕ) : 0 ≤ quad u e := by
  induction e with
  | zero => norm_num [quad]
  | succ e ih => rw [quad]; positivity

lemma quad_step {x y u : ℝ} (hx : 0 ≤ x) (hi : x ≤ 1/2) (hy : 0 ≤ y)
    (hu : y ≤ u) (e : ℕ) :
    (x+y)^(e+2) ≤ quad u e * x^2 + (e+2:ℝ)*u^e*y*x + u^e*y^2 := by
  have up : 0 ≤ u := hy.trans hu
  induction e with
  | zero => simp only [Nat.cast_zero,quad,pow_zero]; norm_num; exact le_of_eq (by ring)
  | succ e ih =>
    rw [show e+1+2=e+2+1 by omega,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
    have hq := mul_le_mul_of_nonneg_left (add_le_add hi hu)
      (mul_nonneg (quad_pos up e) (sq_nonneg x))
    have ht := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (e+2:ℝ)*u^e*x^2 by positivity)
    have ht' := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (↑e+3:ℝ)*u^e*y*x by positivity)
    have ht'' := mul_le_mul_of_nonneg_left hu (show 0 ≤ u^e*y^2 by positivity)
    rw [quad,pow_succ u e]
    push_cast; linarith only [hq,ht,ht',ht'']

def mass (e : ℕ) (T : ℝ) :=
  quad (T/90) e * 0.472 + (e+2:ℝ)*(T/90)^e*0.114*T + (T/90)^e*0.84*T^2

theorem aggregate (hn : 8192 ≤ n) {S : Finset Nat.Primes} (hs : 25*S.card ≤ 21*n)
    {T y : ℝ} (e : ℕ) (hy : 0 ≤ y) (ht : √(n:ℝ)*y ≤ T) :
    ∑ p ∈ S, (invp p+y)^(e+2) ≤ mass e T := by
  have sn := sqrt_nonneg (n:ℝ)
  have th := (mul_nonneg sn hy).trans ht
  have lo : 90 ≤ √(n:ℝ) := by
    have h : (8192:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_sqrt (npos hn).le]
  have hu : y ≤ T/90 := by nlinarith only [lo,hy,ht]
  apply (sum_le_sum (s:=S) (fun p _ => quad_step (invp_pos p).le (invp_half p) hy hu e)).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul]
  have hsum := (harmonic_bound hn S (by omega)).trans (harmonic_scale hn)
  have s : (S.card:ℝ) ≤ 0.84*n := by
    have : 25*(S.card:ℝ) ≤ 21*n := by exact_mod_cast hs
    linarith
  unfold mass
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (prime_squares S) (quad_pos (by positivity) _)) ?_) ?_
  · apply (mul_le_mul_of_nonneg_left hsum (by positivity :
      0 ≤ (e+2:ℝ)*(T/90)^e*y)).trans
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ (e+2:ℝ)*(T/90)^e*0.114)]
  have e' := pow_le_pow_left₀ (mul_nonneg sn hy) ht 2
  rw [mul_pow,sq_sqrt (npos hn).le] at e'
  apply (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ (T/90)^e*y^2)).trans
  linarith only [mul_le_mul_of_nonneg_left e' (by positivity : 0 ≤ (T/90)^e*0.84)]

end
end BD.Optim
