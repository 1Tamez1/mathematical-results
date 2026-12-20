import Proof.Splitting

/-! Theorem B, asymptotic form. The explicit sequence itself reaches
the indicated logarithm up to a nonnegative sublinear loss. -/
namespace BD
open Real Presentation.DetRange Filter
noncomputable section

variable {n k d r e : ℕ}

lemma overhead_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ)^2 ≤ δ*n := by
  have sm := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sm.def hd] with n hn
  simpa only [Function.comp_apply,Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (log (n:ℝ))),Nat.abs_cast] using hn

lemma allocation_near {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, leading n - log (guaranteed n) ≤ 25*(n/C) + 150*log (n:ℝ)^2 := by
  have p : 0 < C := by linarith
  obtain ⟨N,_,near⟩ := main_near (show 0 < 1/C^2 by positivity)
  filter_upwards [capacity_grows.eventually_ge_atTop 2,
    capacity_grows.eventually_ge_atTop N] with n h hn
  obtain ⟨_,_,_,r,e,eq,a⟩ := recipe_spec h
  apply a.log_bound hc
  have v := near _ hn
  have eq' : (mainRadix (capacity n):ℝ)+r = capacity n := by exact_mod_cast eq
  have rd : (r:ℝ) ≤ mainRadix (capacity n)/C^2 := by
    simp only [div_eq_mul_inv] at v ⊢
    linarith
  have le : (mainRadix (capacity n):ℝ) ≤ n := by
    exact_mod_cast (show mainRadix (capacity n) ≤ n by have := a.lower; omega)
  rw [le_div_iff₀ p]
  rw [le_div_iff₀ (by positivity)] at rd
  linarith

theorem recipe_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, leading n - log (guaranteed n) ≤ ε*n := by
  let C := 1+50/ε
  have hc : 1 ≤ C := by
    unfold C
    have : 0 < 50/ε := by positivity
    linarith
  have p : 0 < C := by linarith
  have h : 50 ≤ ε*C := by
    unfold C
    rw [mul_add,mul_div_cancel₀ _ hε.ne']
    linarith
  filter_upwards [allocation_near hc,overhead_small (show 0 < ε/300 by positivity)]
    with n a b
  have c : 50*((n:ℝ)/C) ≤ ε*n := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]
  linarith

lemma volume_upper (L : List ℕ) (v : Valid L k) (sz : 8*L.sum ≤ n) :
    log (volume L) ≤ 4*L.sum*log ((n:ℝ)/8) := by
  induction L with
  | nil => simp [volume]
  | cons d L ih =>
    have tail : Valid L k := fun x hx => v x (by simp [hx])
    obtain ⟨_,p,_⟩ := v d (by simp)
    rw [List.sum_cons] at sz ⊢
    have low : (d:ℝ) ≤ (n:ℝ)/8 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show d*8 ≤ n by omega)
    have pos : 0 < (d:ℝ) := by exact_mod_cast p
    have big : 0 < (volume L:ℝ) := by exact_mod_cast volume_pos L tail
    change log ((d^(4*d-2) * volume L : ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) big.ne',log_pow,
      Nat.cast_sub (by omega : 2 ≤ 4*d)]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    have t := mul_le_mul_of_nonneg_left (log_le_log pos low)
      (by positivity : 0 ≤ 4*(d:ℝ))
    linarith only [t,ih tail (by omega),log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast p)]

theorem recipe_upper (h : 2 ≤ capacity n) : log (guaranteed n) ≤ leading n := by
  obtain ⟨v,_,s,r,e,u,a⟩ := recipe_spec h
  have lo : 8*(recipe n).sum ≤ n := by rw [s,←u]; have := a.lower; omega
  have t := volume_upper _ v lo
  have q : 8 ≤ n := by have := a.lower; have := a.main; omega
  have nl : (8:ℝ) ≤ n := by exact_mod_cast q
  have p := a.large
  have lg := log_le_log (by exact_mod_cast (show 0 < guaranteed n by unfold guaranteed; omega))
    (show (guaranteed n:ℝ) ≤ volume (recipe n) by exact_mod_cast Nat.sub_le _ 1)
  apply lg.trans (t.trans _)
  rw [leading_eq (by linarith)]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
  have b : 8*((recipe n).sum:ℝ) ≤ n := by exact_mod_cast lo
  linarith

/-- This is a two-sided little-o assertion about the achievable interval
of the explicit algorithm, even in the presence of rounding. -/
theorem deterministic_loss :
    (fun n : ℕ => leading n - log (guaranteed n)) =o[atTop] (fun n => (n:ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [recipe_lower hε,capacity_grows.eventually_ge_atTop 2] with n l h
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (recipe_upper h)),
    Nat.abs_cast] using l

theorem deterministic_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/2*log n - (3/2:ℝ)*n*log 2 - ε*n ≤ log (bStar n) := by
  filter_upwards [recipe_lower hε,eventually_achieved] with n l h
  have t := log_le_log (by exact_mod_cast h.1 : 0 < (guaranteed n:ℝ))
    (by exact_mod_cast h.2.1 : (guaranteed n:ℝ) ≤ bStar n)
  unfold leading at l
  linarith

end
end BD
