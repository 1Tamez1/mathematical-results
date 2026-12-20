import Proof.PivotTest

/-! Sum over small primes and initial steps without a logarithmic
factor multiplying the main Fourier term. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n k T L : ℕ} {H : Pad X k}

lemma power_budget (t : ℕ) {s : Finset (Fin k)} (h : ∀ i ∈ s, i.val < t) :
    ∑ i ∈ s, (1/2:ℝ)^(t-i.val) ≤ 2 := by
  let f : Fin k → ℕ := fun i => t-i.val
  have inj : Set.InjOn f s := by
    intro i hi j hj e
    unfold f at e
    have := h i hi
    have := h j hj
    exact Fin.ext (by omega)
  have incl : s.image f ⊆ range (t+1) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (by unfold f; omega)
  have g (a : ℕ) : ∑ i ∈ range a, (1/2:ℝ)^i = 2-2*(1/2:ℝ)^a := by
    induction a with
    | zero => norm_num
    | succ a ih => rw [sum_range_succ,ih,pow_succ]; ring
  change ∑ i ∈ s, (1/2:ℝ)^(f i) ≤ 2
  rw [←sum_image (f:=fun i => (1/2:ℝ)^i) inj]
  apply (sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)).trans
  rw [g]
  exact sub_le_self _ (by positivity)

lemma prime_budget (r : RangeOK n k T) {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ below T, (a * (1/(p.val:ℝ))^2 + 2/(T:ℝ)^3) ≤ a + 2/(T:ℝ)^2 := by
  let F (i : ℕ) := a*(1/(i:ℝ))^2 + 2/(T:ℝ)^3
  apply le_trans (b:=∑ i ∈ Ico 2 (T+1), F i)
  · apply le_trans (sum_subtype_eq_sum_filter (p:=Nat.Prime) (s:=Ico 2 (T+1)) F).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; unfold F; positivity)
  have hp := r.pos
  have ht : 2 ≤ T := by exact_mod_cast (show (2:ℝ) ≤ T by linarith [r.big])
  simp only [F,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico]
  apply add_le_add
  · exact mul_le_of_le_one_right ha ((reciprocals ht).trans (by norm_num))
  have cnt : ((T+1-2:ℕ):ℝ) ≤ T := by exact_mod_cast (show T+1-2 ≤ T by omega)
  apply (mul_le_mul_of_nonneg_right cnt (by positivity : 0 ≤ 2/(T:ℝ)^3)).trans
  exact le_of_eq (by field_simp)

lemma small_step (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) {i : Fin k}
    (hi : i.val < early k L) :
    pr (fun w => ∃ p : Nat.Primes, p.val ≤ T ∧ miss H p i w) ≤
      (1/2:ℝ)^(early k L-i.val) / 1024 + 2/(T:ℝ)^2 := by
  apply le_trans _ (prime_budget r (by positivity))
  apply le_trans (pr_union (below T) (fun p => miss H p i) ?_)
  · apply sum_le_sum
    intro p hp
    rw [pr_resample i]
    exact expect_le univ_nonempty fun w _ => r.small_test short hi p (mem_below.mp hp) w
  rintro w ⟨p,hp,e⟩
  exact ⟨p,mem_below.mpr hp,e⟩

def small_bad (H : Pad X k) (L T : ℕ) (w : Seeds X k) :=
  ∃ i : Fin k, i.val < early k L ∧ ∃ p : Nat.Primes, p.val ≤ T ∧ miss H p i w

theorem small_bound (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) :
    pr (small_bad H L T) ≤ 1/4 := by
  let s := univ.filter (fun i : Fin k => i.val < early k L)
  have lt (i) (hi : i ∈ s) : i.val < early k L := (mem_filter.mp hi).2
  apply le_trans (pr_union s (fun i w => ∃ p : Nat.Primes, p.val ≤ T ∧ miss H p i w)
    (by rintro w ⟨i,hi,e⟩; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,e⟩))
  apply (sum_le_sum (s:=s) (fun i hi => small_step r short (lt i hi))).trans
  rw [sum_add_distrib,←sum_div,sum_const,nsmul_eq_mul]
  have kp : (s.card:ℝ) ≤ k := by exact_mod_cast (by simpa using card_le_univ s : s.card ≤ k)
  have pt := r.pos
  have hi : s.card * (2/(T:ℝ)^2) ≤ 1/8 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [kp,r.columns,show (1:ℝ) ≤ T by linarith [r.big],
      mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ T by linarith [r.big]) pt.le,
      Nat.cast_nonneg (α:=ℝ) k]
  linarith only [hi,power_budget _ lt]

end
end BD.Fair
