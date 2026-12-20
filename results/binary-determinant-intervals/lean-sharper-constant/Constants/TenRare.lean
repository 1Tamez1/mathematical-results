import Constants.TenWindow

/-! A finite pattern test handles each support size from three through five. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}
variable {A : Square n} [NeZero n]

def error (n : ℕ) := 2*exp (-10.5*log (n:ℝ))

lemma union_cost (h : 65536 ≤ n) :
    (n:ℝ) * (n * ((n*n+1 : ℝ) * exp (-14.5*log n))) ≤ error n := by
  have hp := npos h
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have e : (n*n+1:ℝ) ≤ 2*(n*n:ℝ) := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (exp_pos _).le) hp.le) hp.le)
  unfold error
  rw [show -10.5*log (n:ℝ) = 4*log n + -14.5*log n by ring,exp_add,
    show (4:ℝ)*log (n:ℝ) = (4:ℕ)*log (n:ℝ) by norm_num,exp_nat_mul,exp_log hp]
  exact le_of_eq (by ring)

def shape (A : Square n) (s : ℕ) (w : Table n) :=
  ∃ S : Finset (Fin n), S.card = s ∧ ∃ q : Place, Hidden (FieldAt q) (draw A w) S univ

lemma pattern_cost (h : 65536 ≤ n) (b : Binary A) (hs : 3 ≤ s) (hu : s ≤ 5) :
    (model (noise h) n).prob (shape A s) ≤ error n := by
  let r := noise h
  have lo : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hi : (s:ℝ) ≤ 5 := by exact_mod_cast hu
  have a : 0 ≤ r.a*s ∧ 1160*(r.a*s) ≤ s :=
    ⟨mul_nonneg r.pos (by positivity),by
      linarith only [mul_le_mul_of_nonneg_right (noise_small h) (Nat.cast_nonneg (α:=ℝ) s)]⟩
  have t := single_taylor r s (c:=0.99) (by norm_num) (by linarith) (by nlinarith [a.1,a.2])
  have k := log_le_log (by norm_num : (0:ℝ) < 2^16) (show (2:ℝ)^16 ≤ n by exact_mod_cast h)
  rw [log_pow] at k
  push_cast at k
  have x : (2:ℝ)^(2^s:ℕ) ≤ exp ((s-2:ℝ)*log (n:ℝ)) := by
    rw [←log_le_iff_le_exp (by positivity),log_pow]
    interval_cases s <;> norm_num <;> linarith [log_two_gt_d9]
  apply (patterns r b s).trans
  unfold error
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  apply le_trans (times_exp (by positivity) (mul_nonneg (by positivity)
    (pow_nonneg (single_nn _ _) _)) (choose_raw (by omega : 8192≤n) s)
      (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) x (pow_to_exp (single_nn _ _) t _)))
  rw [exp_le_exp]
  have z : r.a*n = 4.975*log (n:ℝ) := noise_eq h
  linarith only [congrArg (fun y : ℝ => y*s) z,base_log h,
    mul_le_mul_of_nonneg_right lo (by linarith [base_log h] : 0 ≤ log (n:ℝ))]

lemma quick_small (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => unseen (draw A w) univ (protectedWidth n) 3)
      ≤ 4*error n := by
  let μ := model (noise h) n
  let V := fun w => unseen (draw A w) univ (protectedWidth n) 6
  have v : μ.prob V ≤ error n := by
    apply le_trans _ (union_cost h)
    apply unseen_bound (noise h) b univ (by decide) (by unfold protectedWidth; omega)
      (q:=96*n/100+1) (by rw [card_univ,Fintype.card_fin]; unfold protectedWidth; omega)
      (exp_pos _).le
    intro s v hs sm vs
    have a : 96*(n:ℝ) ≤ 100*((96*n/100+1:ℕ):ℝ) := by
      exact_mod_cast (show 96*n ≤ 100*(96*n/100+1) by omega)
    exact pass_one_cost h hs (by unfold protectedWidth at sm;unfold firstPass;omega) vs
      (by linarith [npos h]) (by intro;linarith)
  apply le_trans (b:=μ.prob (fun w => shape A 3 w ∨ shape A 4 w ∨ shape A 5 w ∨ V w))
  · apply μ.prob_mono
    rintro w ⟨S,hs,sz,q⟩
    by_cases sm : S.card=3
    · exact Or.inl ⟨S,sm,q⟩
    right
    by_cases u : S.card=4
    · exact Or.inl ⟨S,u,q⟩
    right
    by_cases e : S.card=5
    · exact Or.inl ⟨S,e,q⟩
    exact Or.inr ⟨S,by omega,sz,q⟩
  rw [show 4*error n = error n+(error n+(error n+error n)) by ring]
  apply (μ.or_le _ _).trans
  apply add_le_add (pattern_cost h b (by decide) (by decide))
  apply (μ.or_le _ _).trans
  exact add_le_add (pattern_cost h b (by decide) (by decide))
    ((μ.or_le _ _).trans (add_le_add (pattern_cost h b (by decide) (by decide)) v))

end
end BD.Optim.Ten
