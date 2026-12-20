import Proof.FlipScale

/-! Hidden supports, active tests and repeated failures for the stated independent bit flips. -/
namespace BD.Flip
open Real Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℤ}

def half (n : ℕ) [NeZero n] := Iio (halfway n)

omit [NeZero n] in
lemma counts (h : cutoff ≤ n) :
    (n:ℝ) * (n * ((n*n+1 : ℝ) * exp (-8*clock n))) ≤ exp (-6*clock n) := by
  have hn := log4 h
  have p := real_pos h
  have sz : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := size h; omega)
  have ss : (n*n+1:ℝ) ≤ exp (1 + log n + log n) := by
    apply le_trans (b:=(2:ℝ)*n*n)
    · nlinarith
    rw [exp_add,exp_add,exp_log p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two_exp p.le) p.le
  have e : (n:ℝ) ≤ exp (log n) := (exp_log p).ge
  have b := mul_le_mul_of_nonneg_right ss (exp_pos (-8*clock n)).le
  rw [←exp_add] at b
  apply le_trans (times_exp p.le (by positivity) e (times_exp p.le (by positivity) e b))
  rw [exp_le_exp]; unfold clock; linarith

lemma unseen_cost (h : cutoff ≤ n) (b : Binary A) :
    (model (rate h) n).prob (fun w => unseen (draw A w) (half n) (m n) L) ≤
      exp (-6*clock n) := by
  have sz : (half n).card = n/2 := Fin.card_Iio _
  apply le_trans _ (counts h)
  exact unseen_bound (rate h) b (half n) (by decide)
    (by have := size h; unfold m; omega) (q:=n/3)
    (by rw [sz]; exact (room h).2.2.1) (exp_pos _).le (fun _ _ => short_cost h)

/-- Under the original independent noise law, even the union of all short
supports fits inside fewer than 200 positions, separately at every prime. -/
theorem lemma_four_union (h : cutoff ≤ n) (b : Binary A) :
    (model (rate h) n).prob (fun w => ∃ p : Nat.Primes, ¬ ∃ S : Finset (Fin n),
      S.card < L ∧ ∀ v : Fin n → PF p, relation (PF p) (draw A w) (half n) v →
      (supp v).card ≤ n/10000 → supp v ⊆ S) ≤ exp (-6*clock n) := by
  apply le_trans _ (unseen_cost h b)
  apply Law.prob_mono
  rintro w ⟨p,hp⟩
  by_contra no
  obtain ⟨S,hs,hS⟩ := hidden_union_small no (room h).2.2.2 (by decide) (some p)
  exact hp ⟨S,hs,fun _ rel s => hS _ (Nat.lt_succ_of_le s) (hidden_support rel)⟩

theorem lemma_four (h : cutoff ≤ n) (b : Binary A) :
    (model (rate h) n).prob (fun w => ¬FewShort (draw A w) (half n) (m n) L) ≤
      exp (-6*clock n) :=
  (Law.prob_mono _ (fun _ bad => by
    by_contra no
    exact bad (fewShort_of_no_unseen no (room h).2.2.2 (by decide)))).trans (unseen_cost h b)

/-- A bound for the next row under *any* fixed prefix. No short-relation
hypothesis is used for rows before halfway. -/
theorem lemma_five (h : cutoff ≤ n) (b : Binary A)
    (P : Matrix (Fin n) (Fin n) ℤ) (p : Nat.Primes) (j : Fin n)
    (early : j.val + K n ≤ n)
    (ok : halfway n ≤ j → FewShort P (half n) (m n) L) :
    ((coin (rate h)).iid (Fin n)).prob (fun w =>
      vec (PF p) (trial (A j) w) ∈ rows (PF p) P (Iio j)) ≤ 1/(n:ℝ)^10 := by
  have sp : Spread (rows (PF p) P (Iio j)) (m n) (l n) := by
    intro W sub hW
    have rs := rows_rank_le (K:=PF p) P (Iio j)
    rw [Fin.card_Iio] at rs
    have pay := (step_size h).2.2
    by_cases mid : halfway n ≤ j
    · exact active_of_few p (ok mid) W
        ((rows_mono (Iio_subset_Iio mid)).trans sub) (by rw [Fintype.card_fin]; omega)
    have jt : j.val < n/2 := lt_of_not_ge mid
    have x := outside_bound W
    rw [Fintype.card_fin] at x
    have := (room h).1
    omega
  have u := (affine (rate h) _ (b j) _ 0 sp).trans (long_tail h)
  have e : exp (-10 * log n) = 1/(n:ℝ)^10 := by
    rw [neg_mul,exp_neg,one_div,←exp_log (pow_pos (real_pos h) 10),log_pow]
    norm_num
  simpa only [add_zero,e] using u

lemma repeats_cost (h : cutoff ≤ n) (b : Binary A) :
    (model (rate h) n).prob (fun w => Regular (draw A w) (half n) (m n) L ∧
      (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (l n+L+C)) ≤ exp (-6*clock n) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := size h; omega)
  have size : (n.choose C : ℝ) * (allowance (rate h) (l n) (m n))^C ≤ exp (-8*clock n) := by
    have nn := allowance_nn (rate h) (l n) (m n)
    apply le_trans (times_exp (by positivity) (pow_nonneg nn _) (choose_cost h _)
      (pow_to_exp nn (long_tail h) _))
    rw [exp_le_exp]; unfold clock C
    push_cast; linarith [log4 h]
  apply le_trans (repeated_bound (rate h) b (room h).1 (room h).2.1 L C)
  apply le_trans _ (counts h)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact le_trans (mul_le_mul_of_nonneg_left size (by positivity)) (le_mul_of_one_le_left (by positivity) hn)

def bad (B : Matrix (Fin n) (Fin n) ℤ) :=
  ¬FewShort B (half n) (m n) L ∨ (B.det ≠ 0 ∧ ¬deficiency B (K n+C))

theorem rare (h : cutoff ≤ n) (b : Binary A) :
    (model (rate h) n).prob (fun w => bad (draw A w)) ≤ exp (-5*clock n) := by
  have sum : exp (-6*clock n) + exp (-6*clock n) ≤ exp (-5*clock n) := by
    have hh : (2:ℝ) ≤ exp (clock n) :=
      two_exp.trans (exp_monotone (by unfold clock; linarith [log4 h]))
    rw [←two_mul,show -5*clock n = clock n + -6*clock n by ring,exp_add]
    exact mul_le_mul_of_nonneg_right hh (exp_pos _).le
  apply le_trans _ sum
  apply le_trans _ (add_le_add (unseen_cost h b) (repeats_cost h b))
  apply le_trans _ (Law.or_le _ _ _)
  apply Law.prob_mono
  intro w e
  by_cases u : unseen (draw A w) (half n) (m n) L
  · exact Or.inl u
  have few := fewShort_of_no_unseen u (room h).2.2.2 (by decide)
  have reg : Regular (draw A w) (half n) (m n) L := by
    by_contra no
    exact u (small_witness no)
  obtain ⟨nz,f⟩ := e.resolve_left (not_not.mpr few)
  exact Or.inr ⟨reg,nz,fun d => f (fun p =>
    (d p).trans (Nat.add_le_add_right (step_size h).2.2 _))⟩

theorem lemma_six (h : cutoff ≤ n) (b : Binary A) :
    (model (rate h) n).prob (fun w =>
      (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (K n+C)) ≤ exp (-5*clock n) :=
  (Law.prob_mono _ (fun _ e => Or.inr e)).trans (rare h b)

end
end BD.Flip
