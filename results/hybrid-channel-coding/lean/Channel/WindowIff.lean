import Channel.Lower
import Channel.Transfer

/-! Restore an admissible scale from the two polynomial inequalities
in RealCode.limits. Thus the printed theorem alone suffices for both
the rate converse and the conversion to a Borel scheme. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {j s k m r M : ℕ} {a w U Z T L ε δ p : ℝ}

lemma restore_window (hj : 0 < j) (hs : 0 < s) (ha : 0 < a) (hw : 0 ≤ w) (hu : 0 ≤ U)
    (ht : 0 < T) (hz : 0 < Z) (hp : 0 ≤ p) (e : a ≤ U * (2*w*T)^s)
    (f : a^(j+s) ≤ U^j * p^s * (2*w*Z)^(j*s)) :
    Window w U p a T Z j s := by
  have t : 0 < p := by
    refine lt_of_le_of_ne hp ?_
    intro z
    rw [← z,zero_pow hs.ne',mul_zero,zero_mul] at f
    exact (pow_pos ha _).not_ge f
  let R := (p * Z^j / a)^((j:ℝ)⁻¹)
  have v : 0 < R := by unfold R; positivity
  have h : R^j = p * Z^j / a := Real.rpow_inv_natCast_pow (by positivity) hj.ne'
  have g : a ≤ U * (2*w*R)^s := by
    apply (pow_le_pow_iff_left₀ ha.le (by positivity) hj.ne').mp
    apply le_of_mul_le_mul_right _ (pow_pos ha s)
    rw [← pow_add]
    refine f.trans_eq ?_
    rw [mul_pow (2*w) Z,mul_pow U,← pow_mul,Nat.mul_comm s j,mul_pow (2*w) R,
      pow_mul R,h,div_pow,mul_pow p,← pow_mul]
    field_simp
  refine ⟨min T R,lt_min ht v,min_le_left _ _,?_,?_⟩
  · rcases min_choice T R with q|q
    · rwa [q]
    rwa [q]
  exact (le_div_iff₀' ha).mp ((pow_le_pow_left₀ (lt_min ht v).le (min_le_right _ _) j).trans_eq h)

lemma regimes_iff (ha : 0 < a) (hw : 0 ≤ w) (hu : 0 ≤ U) (ht : 0 < T) (hz : 0 < Z)
    (hp : 0 ≤ p) :
    Regimes w U p a T Z k ↔
      a ≤ U ∨ ∃ j, 0 < j ∧ j ≤ k ∧ Window w U p a T Z j (k-j+1) := by
  unfold Regimes
  apply or_congr_right
  constructor
  · rintro ⟨j,h,b,e,f⟩
    rw [show k+1 = j+(k-j+1) by omega] at f
    exact ⟨j,h,b,restore_window h (Nat.succ_pos _) ha hw hu ht hz hp e f⟩
  rintro ⟨j,h,b,g⟩
  have y := g.eliminate hw hu ha.le
  rw [show j+(k-j+1) = k+1 by omega] at y
  exact ⟨j,h,b,y⟩

lemma limits_opportunity (C : RealCode (k+m) k M L) (h : RangeOK L ε δ) (hp : 0 ≤ p)
    (b : p ≤ 1/2) (d : δ ≤ ε) (g : C.Reliable (meshN k L ε δ) ε δ p) :
    Opportunity k m M L ε δ p := by
  have f := (C.limits h b g).2.2 (Nat.le_add_right k m) d
  rw [add_tsub_cancel_left] at f
  have t := h.tolerance
  have q := zero_lt_one.trans_le h.slope
  have z : 0 < extent k δ := by have := h.positive; unfold extent; positivity
  exact (regimes_iff (quota_pos (k+m) k) (by positivity) (by positivity) z
    (mul_pos q z) hp).mp f

theorem limits_lower (C : RealCode (k+m) k M L) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (hp : 0 ≤ p) (e : p ≤ 1/2) (g : C.Reliable (meshN k L ε δ) ε δ p) :
    price k m (1/ε) L δ p ≤ lowerLoss k m * M := by
  have l := h.tolerance
  have z : 0 < 1 / ε := by positivity
  have c := zero_lt_one.trans_le h.slope
  have u := (lower_floor C h e g).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ (credit k m)) (Nat.cast_nonneg (α:=ℝ) M))
  rcases le_total ε δ with d|d
  · have f : 1 ≤ 1/ε * δ := by rw [one_div,le_inv_mul_iff₀ l,mul_one]; exact d
    rwa [price_high _ _ _ _ z.le f]
  have q := (limits_opportunity C h hp e d g).fund l v (levels_bounds l v).2.2 h.positive c
  have b := funded_lower q c h.positive z (level_control l v).2.1
  exact max_le u (b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem limits_uniform {C : RealCode (k+m) k M L} (h : RangeOK L ε δ) (v : ε ≤ 1)
    (hp : 0 ≤ p) (e : p ≤ 1/2) (g : Pass C (uniform (k+m)) ε δ p) :
    price k m (1/ε) L δ p ≤ lowerLoss k m * M := by
  obtain ⟨A,t⟩ := g.uniform_reliable (meshN k L ε δ)
  exact limits_lower A h v hp e t

theorem limits_conversion (C : RealCode (k+m) k M L) (h : RangeOK L ε δ)
    (v : ε ≤ 1) (hp : 0 ≤ p) (e : p ≤ 1/2) (d : δ ≤ ε)
    (g : C.Reliable (meshN k L ε δ) ε δ p) :
    Bought (k+m) k L ε δ p (comparison k m) M := by
  obtain ⟨z,y,q⟩ := levels_bounds h.tolerance v
  have f : 0 < M := Nat.zero_lt_of_lt (C.digital 0).isLt
  exact funded_shared (fixed_comparison k m) h hp (by linarith) z y q d f
    ((limits_opportunity C h hp e d g).fund h.tolerance v q h.positive (zero_lt_one.trans_le h.slope))

end
end Channel
