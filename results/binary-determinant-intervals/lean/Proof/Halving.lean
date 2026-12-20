import Proof.Step

/-! A stage of 6r steps halves the allowed deficiency. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {B : Matrix Y Y ℤ} {k r N : ℕ} {R C : ℝ}

lemma bound_count (b : Binary A) (hn : Fintype.card X ≤ N) (T : ℕ) :
    ((largeSet T A).card:ℝ) ≤ (N:ℝ)^2 := by
  rw [sq]
  exact_mod_cast (largeSet_card b T).trans (Nat.mul_le_mul hn hn)

lemma initial_score (b : Binary A) (d : deficiency A (4*r)) (hn : Fintype.card X ≤ N)
    (hR : 1 ≤ R) (T : ℕ) : score T R A ≤ (N:ℝ)^2 * R^(8*r) := by
  have rp : 0 < R := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (bound_count b hn T)
    (by positivity : 0 ≤ R^(8*r)))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _ => pow_le_pow_right₀ hR (show 2*defect A p ≤ 8*r by have := d p; omega)

lemma score_induction (hc : 0 ≤ C) (hR : 64 ≤ R) (i : ℕ) (hi : i < 8*r) :
    C * R^(2*r) + (2*C*R^(2*r) + C*R^(8*r-i)) / R ≤
      2*C*R^(2*r) + C*R^(8*r-(i+1)) := by
  have rp : 0 < R := by linarith
  rw [show 8*r-i = 8*r-(i+1)+1 by omega,pow_succ R (8*r-(i+1)),add_div,
    ← mul_assoc C _ R,mul_div_cancel_right₀ _ rp.ne']
  have aux : 2*C*R^(2*r)/R ≤ C*R^(2*r) := by
    rw [div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ R by linarith)
      (by positivity : 0 ≤ C * R^(2*r))]
  linarith

lemma run_steps (b : Binary A) (nz : A.det ≠ 0) (d : deficiency A (4*r)) (hk : 16 ≤ k)
    (hr : 2 ≤ r) (i : ℕ) (hi : i ≤ 6*r) (size : Fintype.card X + i * stepCost k ≤ N) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y = Fintype.card X + i * stepCost k ∧ Binary B ∧ B.det ≠ 0 ∧
      |A.det| ≤ (2:ℤ)^i * |B.det| ∧
      (∀ p : Nat.Primes, p.val ≤ alphabet k → defect B p ≤ r ∨ defect B p + i ≤ 4*r) ∧
      score (alphabet k) (base k r) B ≤
        2*(N:ℝ)^2*(base k r)^(2*r) + (N:ℝ)^2*(base k r)^(8*r-i) := by
  have br := base_min hk hr
  have rp : 0 < base k r := by linarith
  induction i with
  | zero =>
    simp only [zero_mul,add_zero] at size
    refine ⟨X,inferInstance,inferInstance,A,by simp,b,nz,by simp,
      fun p _ => Or.inr (by simpa using d p),?_⟩
    rw [Nat.sub_zero]
    exact (initial_score b d size (by linarith) _).trans (le_add_of_nonneg_left (by positivity))
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at size
    obtain ⟨Y,_,_,B,c,bb,nB,dt,sm,sc⟩ := ih (by omega) (by omega)
    obtain ⟨Z,_,_,D,u,bD,nD,det,red,scoreD⟩ := single_step bb nB hk hr
    have cs : Fintype.card Z ≤ N := by rw [u,c]; exact size
    refine ⟨Z,inferInstance,inferInstance,D,by rw [u,c,Nat.succ_mul,add_assoc],bD,nD,?_,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact dt.trans (mul_le_mul_of_nonneg_left det (by positivity))
    · intro p hp
      rcases red p hp with h|h
      · exact Or.inl h
      rcases sm p hp with l|l
      · exact Or.inl (by omega)
      exact Or.inr (by omega)
    apply scoreD.trans
    apply le_trans _ (score_induction (sq_nonneg (N:ℝ)) br (r:=r) i (by omega))
    exact add_le_add (mul_le_mul_of_nonneg_right (bound_count bD cs _) (by positivity))
      (div_le_div_of_nonneg_right sc rp.le)

theorem halve (b : Binary A) (nz : A.det ≠ 0) (d : deficiency A (4*r)) (hk : 16 ≤ k)
    (hr : 2 ≤ r) (size : Fintype.card X + (6*r) * stepCost k ≤ N)
    (room : 3*(N:ℝ)^2 < (base k r)^(2*r)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y = Fintype.card X + (6*r) * stepCost k ∧ Binary B ∧ B.det ≠ 0 ∧
      |A.det| ≤ (2:ℤ)^(6*r) * |B.det| ∧ deficiency B (2*r) := by
  obtain ⟨Y,_,_,B,c,bb,nB,dt,sm,sc⟩ := run_steps b nz d hk hr _ le_rfl size
  refine ⟨Y,inferInstance,inferInstance,B,c,bb,nB,dt,?_⟩
  intro p
  by_contra! h
  have z : alphabet k < p.val := lt_of_not_ge (by
    intro e
    have := sm p e
    omega)
  have incl := (in_largeSet nB).mpr ⟨show 0 < defect B p by omega,z⟩
  have br := base_min hk hr
  have rp : 0 < base k r := by linarith
  have v : (base k r)^(4*r) ≤ score (alphabet k) (base k r) B :=
    le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ base k r)
      (show 4*r ≤ 2*defect B p by omega))
      (single_le_sum (f:=wt (base k r) B) (fun _ _ => wt_nn rp.le _ _) incl)
  rw [show 8*r-6*r = 2*r by omega] at sc
  rw [show 4*r = 2*r+2*r by omega,pow_add] at v
  have e := mul_lt_mul_of_pos_right room (by positivity : 0 < base k r ^ (2*r))
  linarith only [v,sc,e]

end
end BD
