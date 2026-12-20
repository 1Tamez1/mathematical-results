import Constants.Scale

/-! The first pass controls short relations including both orientations.
For triples the first-order term of the one-axis bound matters. -/
namespace BD.Optim
open Real Finset Flip
open scoped Classical
noncomputable section
variable {n s v q : ℕ}

lemma single_taylor (r : Rate) (s : ℕ) {c : ℝ} (_hc : 0 ≤ c)
    (le : 2*c*(r.a*s) ≤ 1) (pay : c*(1+2*(r.a*s)+2*(r.a*s)^2) ≤ 1+r.a*s) :
    single r s ≤ exp (-(c*(r.a*s))) := by
  let z := r.a*s
  have p : 0 ≤ z := mul_nonneg r.pos (Nat.cast_nonneg _)
  have f : (1-2*r.a)^s ≤ exp (-(2*z)) := by
    apply (pow_to_exp (sub_nonneg.mpr r.half)
      (show 1-2*r.a ≤ exp (-(2*r.a)) by linarith [add_one_le_exp (-(2*r.a))]) s).trans
    rw [exp_le_exp]; unfold z; linarith
  have h : exp (-(2*z)) ≤ 1-2*c*z := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (by positivity))
      (sub_nonneg.mpr le))
    change c*(1+2*z+2*z^2) ≤ 1+z at pay
    change 1 ≤ (1-2*c*z)*(1+2*z+(2*z)^2/2)
    linarith only [mul_le_mul_of_nonneg_right pay p]
  change single r s ≤ exp (-(c*z))
  unfold single
  linarith only [f,h,add_one_le_exp (-(c*z))]

lemma single_local (h : 8192 ≤ n) (hs : 3 ≤ s) (sm : s ≤ 12) :
    ∃ c : ℝ, 0 ≤ c ∧ 47 + 2*s ≤ 19.4*c*s ∧
      single (noise h) s ≤ exp (-(c*((noise h).a*s))) := by
  let r := noise h
  let z := r.a * s
  have zp : 0 ≤ z := mul_nonneg r.pos (Nat.cast_nonneg _)
  have up : 45*z ≤ s := by
    unfold z r
    linarith only [mul_le_mul_of_nonneg_right (noise_small h) (Nat.cast_nonneg (α:=ℝ) s)]
  rcases le_or_gt s 3 with three|more
  · have eq : (s:ℝ) = 3 := by exact_mod_cast (show s = 3 by omega)
    have ub : z ≤ 1/15 := by linarith
    refine ⟨0.92,by norm_num,by linarith,single_taylor r s (by norm_num) ?_ ?_⟩
    · change 2*0.92*z ≤ 1; linarith
    change 0.92*(1+2*z+2*z^2) ≤ 1+z
    nlinarith
  rcases le_or_gt s 6 with six|more'
  · have sl : (4:ℝ) ≤ s := by exact_mod_cast (show 4 ≤ s by omega)
    have su : (s:ℝ) ≤ 6 := by exact_mod_cast six
    have ub : z ≤ 2/15 := by linarith
    refine ⟨0.75,by norm_num,by linarith,single_taylor r s (by norm_num) ?_ ?_⟩
    · change 2*0.75*z ≤ 1; linarith
    change 0.75*(1+2*z+2*z^2) ≤ 1+z
    nlinarith
  have sl : (7:ℝ) ≤ s := by exact_mod_cast (show 7 ≤ s by omega)
  have su : (s:ℝ) ≤ 12 := by exact_mod_cast sm
  have ub : z ≤ 4/15 := by linarith
  refine ⟨0.6,by norm_num,by linarith,single_taylor r s (by norm_num) ?_ ?_⟩
  · change 2*0.6*z ≤ 1; linarith
  change 0.6*(1+2*z+2*z^2) ≤ 1+z
  nlinarith

lemma short_linear (h : 8192 ≤ n) (vs : v ≤ s) {c : ℝ}
    (hc : 0 ≤ c) {b : ℝ} (hq : b*n ≤ q)
    (pay : 47 + 2*(s:ℝ) ≤ 20*b*c*s)
    (tail : single (noise h) s ≤ exp (-(c*((noise h).a*s)))) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-47*log (n:ℝ)) := by
  let r := noise h
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    (choose_raw h s) (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) (choose_raw h v)
      (pow_to_exp (single_nn _ _) tail _)))
  rw [exp_le_exp]
  have x : 0 ≤ log (n:ℝ) := by linarith [ln9 h]
  have v' : (v:ℝ) ≤ s := by exact_mod_cast vs
  have p := mul_le_mul_of_nonneg_right hq
    (mul_nonneg hc (mul_nonneg (noise h).pos (Nat.cast_nonneg (α:=ℝ) s)))
  linarith only [p, mul_le_mul_of_nonneg_right v' x, mul_le_mul_of_nonneg_right pay x,
    congrArg (fun y : ℝ => b*c*s*y) (noise_eq h)]

lemma pass_one_cost (h : 8192 ≤ n) (hs : 3 ≤ s) (sm : s < firstWidth n) (vs : v ≤ s)
    (hq : 0.72*(n:ℝ) ≤ q) (hl : s ≤ 12 → 0.97*(n:ℝ) ≤ q) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-47*log (n:ℝ)) := by
  by_cases small : s ≤ 12
  · obtain ⟨c,p,pr,t⟩ := single_local h hs small
    exact short_linear h vs p (hl small) (by linarith) t
  have lo : (13:ℝ) ≤ s := by exact_mod_cast (show 13 ≤ s by omega)
  have t := one_exp (noise h) s
  rcases le_total ((noise h).a*s) 1 with a|a
  · rw [min_eq_left a] at t
    exact short_linear h vs (by norm_num : (0:ℝ) ≤ 2/5) hq (by linarith) t
  rw [min_eq_right a] at t
  unfold firstWidth at sm
  have ub : 48*(s:ℝ) ≤ n := by exact_mod_cast (show 48*s ≤ n by omega)
  have v' : (v:ℝ) ≤ s := by exact_mod_cast vs
  have bs := choose_bar (show s ≤ n by omega) (by norm_num) fortyEight
  have bv := choose_bar (show v ≤ n by omega) (by norm_num) fortyEight
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    bs (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) bv
      (pow_to_exp (single_nn _ _) t _)))
  rw [exp_le_exp]
  linarith [x900 h,npos h]

end
end BD.Optim
