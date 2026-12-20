import Constants.Late

/-! The two corners handle all primes absent from the old determinant.
For old primes we also use the old-coordinate support estimate. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

variable {T : ℕ} [NeZero T]
lemma harmonic_small (hn : 8192 ≤ n) {S : Finset Nat.Primes} (s : S.card ≤ n) :
    (∑ p ∈ S, invp p) ≤ (n:ℝ)/800 := by
  have t : (8192:ℝ) ≤ n := by exact_mod_cast hn
  exact (harmonic_bound hn S s).trans (by linarith [x900 hn])

lemma sieve_unused (ht : 8192 ≤ T) (S : Finset Nat.Primes) (hs : S.card ≤ T) :
    ∑ p ∈ S, (atom T p.val)^2 ≤ (∑ p ∈ S, invp p^2) + 0.004 := by
  have t : (8192:ℝ) ≤ T := by exact_mod_cast ht
  have t0 : (0:ℝ) < T := by exact_mod_cast (show 0<T by omega)
  have u (p : Nat.Primes) :
      atom T p.val ^ 2 ≤ invp p^2 + 2/(T:ℝ)*invp p + (1/(T:ℝ))^2 := by
    apply (pow_le_pow_left₀ (atom_nn _ _) (atom_le T p) 2).trans
    unfold invp; exact le_of_eq (by ring)
  apply (sum_le_sum (s:=S) (fun p _ => u p)).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,add_assoc]
  apply add_le_add le_rfl
  have v : (S.card:ℝ) ≤ T := by exact_mod_cast hs
  apply (add_le_add (mul_le_mul_of_nonneg_left (harmonic_small ht hs)
    (by positivity : 0 ≤ 2/(T:ℝ))) (mul_le_mul_of_nonneg_right v
    (sq_nonneg (1/(T:ℝ))))).trans
  field_simp; linarith

def rowError (n : ℕ) := 1/√(3*↑(4*(n/48):ℕ)+1:ℝ)

lemma row_scale (hn : 8192 ≤ n) :
    0 ≤ rowError n ∧ rowError n ≤ 0.023 ∧ √(n:ℝ)*rowError n ≤ 2.03 := by
  have h : (10000:ℝ)*n ≤ 41209*(3*↑(4*(n/48):ℕ)+1) := by
    exact_mod_cast (show 10000*n ≤ 41209*(3*(4*(n/48))+1) by omega)
  have he : √(n:ℝ)*rowError n ≤ 2.03 :=
    ray_scale (by norm_num) (by linarith : (n:ℝ) ≤ 2.03^2*(3*↑(4*(n/48):ℕ)+1))
  have p : 0 ≤ rowError n := by unfold rowError; positivity
  have lo : 90 ≤ √(n:ℝ) := by
    have e : (8192:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [e,sq_sqrt (npos hn).le,sqrt_nonneg (n:ℝ)]
  exact ⟨p,by nlinarith only [lo,he,p],he⟩

lemma sieve_old (hn : 8192 ≤ n) (ht : 8*n ≤ T) (S : Finset Nat.Primes) (hs : S.card ≤ n) :
    ∑ p ∈ S, atom T p.val * (invp p+rowError n) ≤ (∑ p ∈ S, invp p^2) + 0.24 := by
  haveI : NeZero T := ⟨by omega⟩
  have t : 8*(n:ℝ) ≤ T := by exact_mod_cast ht
  have t0 : (0:ℝ) < T := by exact_mod_cast (show 0<T by omega)
  obtain ⟨p0,p1,p2⟩ := row_scale hn
  have u (p : Nat.Primes) :
      atom T p.val * (invp p + rowError n) ≤ invp p^2 + rowError n*invp p +
        1/(T:ℝ)*invp p + 1/(T:ℝ)*rowError n := by
    apply (mul_le_mul_of_nonneg_right (atom_le T p) (add_nonneg (invp_pos _).le p0)).trans
    unfold invp; exact le_of_eq (by ring)
  apply (sum_le_sum (s:=S) (fun p _ => u p)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul]
  have r : rowError n * (∑ p ∈ S, invp p) ≤ 0.232 := by
    apply (mul_le_mul_of_nonneg_left ((harmonic_bound hn S hs).trans (harmonic_scale hn)) p0).trans
    linarith only [p2]
  have l : 1/(T:ℝ) * (∑ p ∈ S, invp p) ≤ 0.001 := by
    have g := harmonic_small hn hs
    field_simp; linarith
  have v : 8*(S.card:ℝ) ≤ T := by exact_mod_cast (show 8*S.card ≤ T by omega)
  have b : S.card*(1/(T:ℝ)*rowError n) ≤ 0.003 := by
    field_simp; nlinarith only [v,p1,Nat.cast_nonneg (α:=ℝ) S.card]
  linarith only [r,l,b]

def fillFails (T : ℕ) (A : Matrix X X ℤ) (C : Matrix X Bool ℤ)
    (p : Nat.Primes) (z : Seeds X 8 × (Bool → Fin T)) :=
  vec (PF p) (corners (signal z.1) z.2) ∈ topSpan (PF p) A C

lemma old_cost (hn : 8192 ≤ n) (h : Tame A n 1) (C : Matrix X Bool ℤ)
    (p : Nat.Primes) (hp : p ∈ divisors A.det) :
    pr (fillFails T A C p) ≤ atom T p.val * (invp p+rowError n) := by
  have d : 1 ≤ defect A p := missing_prime p hp h.nz
  have e := extend_cost (T:=T) (d:=1) (signal (X:=X) (a:=8)) A C p
    (by have := h.defic p;omega)
  rw [pow_one] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (atom_nn _ _)
  simpa only [pow_one] using robust_hit (a:=8) (k:=4*(n/48)) h.dist.1 p d (by decide)
    (by omega : 0 < n/48) (by unfold firstWidth;omega) (by omega)

lemma unused_cost (nz : A.det ≠ 0) (C : Matrix X Bool ℤ) (p : Nat.Primes)
    (hp : p ∉ divisors A.det) : pr (fillFails T A C p) ≤ atom T p.val^2 := by
  have d : ¬0 < defect A p := fun e => hp ((mem_divisors nz).mpr (defect_positive.mp e))
  apply (extend_cost (T:=T) (d:=2) (signal (X:=X) (a:=8)) A C p (by omega)).trans
  exact mul_le_of_le_one_right (sq_nonneg _) (pr_le _)

end
end BD.Optim
