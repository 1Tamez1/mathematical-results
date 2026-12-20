import Proof.Failures

/-! Explicit bounds for the finite experiment. No asymptotic notation or
unstated probability constants are used in this part. -/
namespace BD
open Real Finset
noncomputable section

structure Scale (n t : ℕ) : Prop where
  tall : 1000000 ≤ t
  large : 10000 * t ≤ n
  grow : (n : ℝ) ≤ exp ((t:ℝ)/1000000)

variable {n t s r q : ℕ}

lemma Scale.size (h : Scale n t) : 1000000 ≤ n := by
  have := h.tall
  have := h.large
  omega

lemma pow_to_exp {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ exp b) (t : ℕ) :
    a^t ≤ exp (t*b) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ ha h t

lemma two_exp : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]

lemma thousand_exp : (1000:ℝ) ≤ exp 10 := by
  have h := pow_to_exp (by norm_num) two_exp 10
  norm_num at h
  linarith

lemma exp_neg_linear {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - min x 1 / 2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
  apply le_trans (b:=(x+1)*(1-min x 1/2))
  · rcases le_total x 1 with h|h
    · rw [min_eq_left h]; nlinarith
    rw [min_eq_right h]; linarith
  rw [mul_comm _ (exp x)]
  apply mul_le_mul_of_nonneg_right (add_one_le_exp x)
  linarith [min_le_right x 1]

lemma fade_exp (h : s ≤ n) (t : ℕ) :
    (fade n s)^t ≤ exp (-((t:ℝ)*(s:ℝ)/(2*n))) := by
  have u : fade n s ≤ exp (-(s:ℝ)/(2*n)) := by
    unfold fade; rw [neg_div]; linarith [add_one_le_exp (-((s:ℝ)/(2*n)))]
  convert pow_to_exp (fade_nn h) u t using 2
  ring

lemma one_blur_exp (hs : s ≤ n) (t q : ℕ) :
    (blur n s 1 t)^q ≤ exp ((q:ℝ) * (-(min ((t:ℝ)*s/(2*n)) 1)/4)) := by
  apply pow_to_exp (blur_nn hs _ _)
  have f := (fade_exp hs t).trans (exp_neg_linear (by positivity))
  rw [blur,pow_one]
  linarith only [f,add_one_le_exp (-(min ((t:ℝ)*s/(2*n)) 1)/4)]

lemma choose_weight (hs : s ≤ n) :
    (n.choose s : ℝ) ≤ exp ((n:ℝ)/1000+10*s) := by
  have term : (1 / 1000 : ℝ)^s * 1^(n-s) * n.choose s ≤ (1/1000+1 : ℝ)^n := by
    rw [add_pow]
    exact single_le_sum (f:=fun i => (1/1000:ℝ)^i * 1^(n-i) * n.choose i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  have ml := mul_le_mul_of_nonneg_right term (by positivity : 0 ≤ (1000:ℝ)^s)
  rw [one_pow,mul_one,mul_right_comm,← mul_pow,show (1/1000:ℝ)*1000 = 1 by norm_num,
    one_pow,one_mul] at ml
  apply ml.trans
  rw [exp_add]
  apply mul_le_mul _ _ (by positivity) (exp_pos _).le
  · convert pow_to_exp (by norm_num) (add_one_le_exp (1/1000)) n using 2; ring
  convert pow_to_exp (by norm_num) thousand_exp s using 2; ring

lemma Scale.choose (h : Scale n t) (s : ℕ) :
    (n.choose s : ℝ) ≤ exp ((s:ℝ)*(t/1000000:ℝ)) := by
  exact le_trans (by exact_mod_cast Nat.choose_le_pow n s)
    (pow_to_exp (Nat.cast_nonneg n) h.grow s)

lemma times_exp {u v a b : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ exp a) (hb : v ≤ exp b) :
    u * v ≤ exp (a+b) := by rw [exp_add]; exact mul_le_mul ha hb hv (exp_pos _).le

lemma Scale.short_cost (h : Scale n t) (hs : 1024 ≤ s) (sm : s < n/4096)
    (rs : r ≤ s) (hq : n ≤ 5*q) :
    (n.choose s : ℝ) * ((n.choose r : ℝ) * (blur n s 1 t)^q) ≤ exp (-8*t) := by
  have sn : s ≤ n := by omega
  have rn : r ≤ n := by omega
  have bn := pow_nonneg (blur_nn sn 1 t) q
  have tail := one_blur_exp sn t q
  have qp : (n:ℝ) ≤ 5*q := by exact_mod_cast hq
  have sp : (1024:ℝ) ≤ s := by exact_mod_cast hs
  have sr : (r:ℝ) ≤ s := by exact_mod_cast rs
  have ne : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases le_total ((t:ℝ)*s/(2*n)) 1 with e|e
  · rw [min_eq_left e] at tail
    have th : (blur n s 1 t)^q ≤ exp (-(t:ℝ)*s/40) := by
      apply tail.trans
      rw [exp_le_exp]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right qp (Nat.cast_nonneg (α:=ℝ) t)]
    apply le_trans (times_exp (by positivity) (by positivity) (h.choose s)
      (times_exp (by positivity) bn (h.choose r) th))
    rw [exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right sp (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right sr (Nat.cast_nonneg (α:=ℝ) t)]
  rw [min_eq_right e] at tail
  have xl : (10000:ℝ)*t ≤ n := by exact_mod_cast h.large
  have xs : (4096:ℝ)*s ≤ n := by exact_mod_cast (show 4096*s ≤ n by omega)
  apply le_trans (times_exp (by positivity) (by positivity) (choose_weight sn)
    (times_exp (by positivity) bn (choose_weight rn) tail))
  rw [exp_le_exp]
  linarith

lemma Scale.long_tail (h : Scale n t) : blur n (n/4096) t t ≤ exp (-(t:ℝ)/32768) := by
  have hs : n/4096 ≤ n := by omega
  have sz := h.size
  have he : (8192:ℝ)*(n/4096 : ℕ) ≥ n := by
    exact_mod_cast (show 8192*(n/4096) ≥ n by omega)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have low : (1000000:ℝ) ≤ t := by exact_mod_cast h.tall
  have first : (1/2:ℝ)^t ≤ exp (-(t:ℝ)/16384) := by
    apply (pow_to_exp (by norm_num : 0 ≤ (1/2:ℝ))
      (show (1/2:ℝ) ≤ exp (-1/2) by linarith [add_one_le_exp (-1/2)]) t).trans
    rw [exp_le_exp]; linarith
  have second : (fade n (n/4096))^t ≤ exp (-(t:ℝ)/16384) := by
    apply (fade_exp hs t).trans
    rw [exp_le_exp]
    field_simp
    linarith only [he]
  have up : blur n (n/4096) t t ≤ 2*exp (-(t:ℝ)/16384) := by
    rw [blur]
    have := mul_nonneg (pow_nonneg (fade_nn hs) t) (by positivity : 0 ≤ (1/2:ℝ)^t)
    linarith
  apply up.trans
  have h2 : (2:ℝ) ≤ exp ((t:ℝ)/32768) := two_exp.trans (exp_monotone (by linarith))
  rw [show -(t:ℝ)/32768 = (t:ℝ)/32768 + -(t:ℝ)/16384 by ring,exp_add]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le

lemma Scale.long_cost (h : Scale n t) :
    (n.choose 1000000 : ℝ) * (blur n (n/4096) t t)^1000000 ≤ exp (-8*t) := by
  have nn := blur_nn (show n/4096 ≤ n by omega) t t
  apply le_trans (times_exp (by positivity) (pow_nonneg nn _) (h.choose _)
    (pow_to_exp nn h.long_tail _))
  rw [exp_le_exp]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) t]

end
end BD
