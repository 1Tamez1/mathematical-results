import Constants.Bootstrap

/-! No final rows are discarded. A large final defect certifies an
upper bound on *each* prefix rank. Test this condition as part of the
past. Use a generating function with different costs at every row. -/
namespace BD.Optim
open Real Finset Matrix Module Submodule Presentation.DetRange Flip
open scoped Classical
noncomputable section

section
variable {Ω I : Type} [Fintype Ω] [Fintype I] [LinearOrder I]

theorem weighted_tests (μ : Law Ω) (f : I → (I → Ω) → Prop) (s : Finset I)
    (u : I → ℝ) (z : ℝ) (hz : 1 ≤ z) (a : ℕ)
    (past : ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ w x, f i (Function.update w j x) = f i w)
    (step : ∀ i ∈ s, ∀ w, μ.prob (fun x => f i (Function.update w i x)) ≤ u i) :
    (μ.iid I).prob (fun w => a ≤ (s.filter fun i => f i w).card) ≤
      exp (∑ i ∈ s, z*u i) / z^a := by
  let ν := μ.iid I
  let g (i : I) (w : I → Ω) := 1 + z * flag (f i w)
  let F (t : Finset I) (w : I → Ω) := ∏ i ∈ t, g i w
  have zp : 0 < z := by linarith
  have g1 (i w) : 1 ≤ g i w :=
    le_add_of_nonneg_right (mul_nonneg zp.le (flag_nn _))
  have pos (t : Finset I) (w) : 0 ≤ F t w := prod_nonneg (fun i _ => zero_le_one.trans (g1 i w))
  have upper (t : Finset I) (sub : t ⊆ s) : ν.E (F t) ≤ exp (∑ i ∈ t, z*u i) := by
    induction t using Finset.induction_on_max with
    | h0 => simp [F,Law.const]
    | step j t lt ih =>
      have jt : j ∉ t := fun hj => (lt j hj).false
      have js := sub (mem_insert_self _ _)
      have ts := (subset_insert j t).trans sub
      rw [sum_insert jt,exp_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih ts) (exp_pos _).le)
      rw [←ν.factor]
      change (μ.iid I).E _ ≤ _
      rw [μ.resample j]
      apply Law.mono
      intro w
      have eq (x) : F (insert j t) (Function.update w j x) =
          F t w * (1+z*flag (f j (Function.update w j x))) := by
        unfold F
        rw [prod_insert jt,mul_comm]
        congr 1
        exact prod_congr rfl fun i hi => by
          unfold g
          rw [past i (ts hi) j js (lt i hi)]
      simp only [eq]
      rw [μ.factor,μ.add,μ.const,μ.factor,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (pos _ _)
      rw [add_comm]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (step j js w) zp.le) _).trans
        (add_one_le_exp _)
  rw [le_div_iff₀ (pow_pos zp _),mul_comm]
  unfold Law.prob
  rw [←Law.factor]
  apply le_trans _ (upper s Subset.rfl)
  apply Law.mono
  intro w
  let T := s.filter (fun i => f i w)
  change z^a * flag (a ≤ T.card) ≤ _
  by_cases small : a ≤ T.card
  · rw [flag_of _ small,mul_one]
    apply (pow_le_pow_right₀ hz small).trans
    rw [← prod_const]
    apply le_trans (b:=F T w)
    · apply prod_le_prod (fun _ _ => zp.le)
      intro i hi
      unfold g
      rw [flag_of _ (mem_filter.mp hi).2,mul_one]
      linarith
    unfold F
    rw [←prod_sdiff (show T ⊆ s from filter_subset _ _)]
    apply le_mul_of_one_le_left (pos T w)
    simpa using prod_le_prod (s:=s \ T) (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
      (fun i _ => g1 i w)
  rw [flag_not _ small,mul_zero]
  exact pos _ _
end

variable {n m L t c : ℕ} [NeZero n] {A : Square n} (r : Rate)

def depth (L t c : ℕ) (j : Fin n) := max t (min c (n-j.val-L))

omit [NeZero n] in
lemma adaptive_spread (p : Nat.Primes) (cut : Fin n)
    (reg : Regular A (Iio cut) m L) (ct : t ≤ c) (fit : cut.val + m + c ≤ n)
    (bad : t+L < defect A p) (j : Fin n) :
    Spread (rows (PF p) A (Iio j)) m (depth L t c j) := by
  intro W sub hW
  have rs := rows_rank_le (K:=PF p) A (Iio j)
  rw [Fin.card_Iio] at rs
  have dt : depth L t c j ≤ c := by unfold depth; omega
  by_cases mid : cut ≤ j
  · have rank := finrank_mono (rows_mono (K:=PF p) (A:=A) (subset_univ (Iio j)))
    rw [← rank_over] at rank
    rw [defect,Fintype.card_fin] at bad
    exact reg (some p) W ((rows_mono (Iio_subset_Iio mid)).trans sub)
      (by rw [Fintype.card_fin]; change finrank (PF p) W + L ≤ n; unfold depth at hW; omega)
  have jt : j.val < cut.val := lt_of_not_ge mid
  have x := outside_bound W
  rw [Fintype.card_fin] at x
  omega

lemma many_all (p : Nat.Primes) (hu : t < defect A p) :
    ∃ (i : Fin n), fails A p i ∧ t ≤ ((Ioi i).filter (fails A p)).card := by
  let R := univ.filter (fails A p)
  have g : ∀ i ∈ Rᶜ, ¬fails A p i := by simp [R]
  have rank := finrank_mono (rows_mono (K:=PF p) (A:=A) (subset_univ Rᶜ))
  rw [good_rank p _ g,← rank_over,card_compl,Fintype.card_fin] at rank
  rw [defect,Fintype.card_fin] at hu
  have big : t < R.card := by omega
  have hn := card_pos.mp (show 0 < R.card by omega)
  let i := R.min' hn
  have hi : i ∈ R := min'_mem R hn
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  apply le_trans (b:=(R.erase i).card) (by rw [card_erase_of_mem hi]; omega)
  apply card_le_card
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  exact mem_filter.mpr ⟨mem_Ioi.mpr (lt_of_le_of_ne (min'_le _ _ mem) ne.symm),(mem_filter.mp mem).2⟩

def late (A : Square n) (m L t c : ℕ) (i : Fin n) (k : slots n)
    (j : Fin n) (w : Table n) :=
  (nextTest (line A) i k j w).hit m (depth L t c j) (line A j (w j))

theorem adaptive_bound (b : Binary A) (cut : Fin n) (ct : t ≤ c) (fit : cut.val+m+c ≤ n)
    {z : ℝ} (hz : 1 ≤ z) :
    (model r n).prob (fun w => Regular (draw A w) (Iio cut) m L ∧
        (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (t+L)) ≤
      (n:ℝ)*((n*n+1 : ℝ)*(exp (∑ j : Fin n, z*allowance r (depth L t c j) m) / z^(t+L))) := by
  let μ := model r n
  let U := exp (∑ j : Fin n, z*allowance r (depth L t c j) m) / z^(t+L)
  apply le_trans (b:=μ.prob (fun w => ∃ (i : Fin n) (k : slots n),
    t+L ≤ ((Ioi i).filter (fun j => late A m L t c i k j w)).card))
  · apply Law.prob_mono
    rintro w ⟨good,nz,fail⟩
    obtain ⟨p,hp⟩ := not_forall.mp fail
    have low := lt_of_not_ge hp
    obtain ⟨i,fi,big⟩ := many_all p low
    obtain ⟨k,hk⟩ := failure_list (binary b w) nz p i fi
    refine ⟨i,k,big.trans (card_le_card ?_)⟩
    intro j hj
    obtain ⟨hi,hj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hi,?_⟩
    unfold late nextTest
    change listed (sample (line A) w) i k = some p at hk
    rw [hk]
    exact ⟨adaptive_spread p cut good ct fit low j,hj⟩
  apply le_trans (μ.index (a:=((n*n+1:ℝ)*U)) ?_) (by rw [Fintype.card_fin])
  intro i
  apply le_trans (μ.index (a:=U) ?_) (by simp [slots])
  intro k
  apply le_trans (weighted_tests _ (late A m L t c i k) (Ioi i)
    (fun j => allowance r (depth L t c j) m) z hz _ ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hz) _)
    apply exp_monotone
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      mul_nonneg (zero_le_one.trans hz) (allowance_nn _ _ _)
  · intro j hj l _ lt w x
    unfold late
    rw [nextTest_seen (mem_Ioi.mp hj) lt.le,Function.update_of_ne lt.ne]
  intro j hj w
  simp only [late,nextTest_seen (mem_Ioi.mp hj) le_rfl,Function.update_self]
  by_cases hv : Spread (nextTest (line A) i k j w).V m (depth L t c j)
  · have u := affine r (A j) (b j) _ 0 hv
    simpa [Test.hit,hv,line] using u
  rw [Law.zero_prob _ (fun _ x => hv x.1)]
  exact allowance_nn _ _ _

end
end BD.Optim
