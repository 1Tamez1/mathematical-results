import Channel.ModDiffuse
import Channel.ModTest
import Channel.TheoremSeven
import Channel.WaistCode
import Channel.SeedSpacing

/-! Theorem 7 with public coins and the all-points criterion.
At zero risk a finite seed still requires the all-points order, even
for an infinite initial slope. -/
namespace Channel.Modulus
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {m r M P : ℕ} {ε δ p : ℝ}

def All (r : ℕ) (ω : ℝ → ℝ) (ε δ : ℝ) (M : ℕ) :=
  ∃ C : Code r M ω, ∀ x, Cube x → C.Good ε δ x

lemma All.short (a : All r ω ε δ M) (q : 0 ≤ p) (e : p ≤ 1) : Short r ω ε δ p M := by
  obtain ⟨C,c⟩ := a
  exact ⟨1,⟨by decide,fun _ => C,fun _ => ∅,fun _ => MeasurableSet.empty,
    fun _ x v _ => c x v,fun _ _ => by simpa [hits] using q⟩,
    by simpa using e.trans (by linarith [Nat.cast_nonneg (α:=ℝ) r] : (1:ℝ) ≤ r+3)⟩

lemma Family.every (a : Family r ω ε δ p M P) (u : p*P < 1) : All r ω ε δ M := by
  obtain ⟨v,F,E,_,g,b⟩ := a
  let i : Fin P := ⟨0,v⟩
  refine ⟨F i,fun x hx => g i x hx fun e => ?_⟩
  have t : 0 < (univ.filter (fun j => x ∈ E j)).card := card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  exact u.not_ge ((Nat.one_le_cast.mpr t).trans (b x hx))

theorem short_zero : Short r ω ε δ 0 M ↔ All r ω ε δ M :=
  ⟨fun a => a.choose_spec.1.every (by simp),fun a => a.short le_rfl zero_le_one⟩

lemma standard_all (s : Shape ω) (a : AllPoints r 1 1 ε δ M) : All r ω ε δ M := by
  obtain ⟨C,c,g⟩ := a
  exact ⟨convert C c (flat_control s C),g⟩

def exactCost (m : ℕ) :=
  max (max (factor m) (loss 1 m)) (Waist.constant (1+m) 1)

lemma exact_one (m : ℕ) : 1 ≤ exactCost m :=
  ((factor_ge m).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma uniform_zero (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) :
    Order (All (1+m) ω ε 0) ((1/ε)^m) (exactCost m) := by
  obtain ⟨A,h,b⟩ := noiseless_project 1 m (le_refl 1) u v
  have g : flatLoss 1 m ≤ exactCost m :=
    ((loss_flat 1 m).trans (le_max_right _ _)).trans (le_max_left _ _)
  refine ⟨?_,A,standard_all s h,b.trans (mul_le_mul_of_nonneg_right g (by positivity))⟩
  rintro M ⟨C,c⟩
  have w := Waist.continuous_code (C.control.continuous s) u C.decode (fun x hx =>
    ⟨C.digital x,(within_dist u.le).mp (c x hx _ (Within.self _ le_rfl))⟩)
  rw [add_tsub_cancel_left] at w
  exact w.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem all_orders (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : 0 ≤ δ) (dd : δ ≤ 1) :
    Order (All (1+m) ω ε δ) (max ((1/ε)^m) ((1/ε)^(1+m)*δ)) (exactCost m) := by
  rcases d.eq_or_lt with z|z
  · subst δ
    rw [mul_zero,max_eq_left (by positivity)]
    exact uniform_zero s m u v
  obtain ⟨A,h,b⟩ := (positive_all 1 m ⟨le_rfl,u,z,dd⟩ v).2
  rw [allPrice_reduced 1 m (by positivity) z.le dd le_rfl,
    floorPrice,volumePrice,pow_one] at b
  have y : 1 ≤ (1/ε)^m := one_le_pow₀ ((one_le_div u).mpr v)
  have e := le_max_left ((1/ε)^m) ((1/ε)^(1+m)*δ)
  have f := le_max_right ((1/ε)^m) ((1/ε)^(1+m)*δ)
  have g : loss 1 m ≤ exactCost m := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨?_,A,standard_all s h,b.trans (mul_le_mul g (max_le
    (max_le (y.trans e) f) e) (by positivity) (zero_le_one.trans (exact_one m)))⟩
  intro M a
  have w := (positive s m u v z dd le_rfl (by norm_num)).1.1 M
    ((a.short le_rfl zero_le_one).worst)
  rw [rate,stage,zero_mul,s.zero,max_eq_left z.le,div_self z.ne',mul_one] at w
  refine (max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))).trans
    (w.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  exact (le_max_left _ _).trans (le_max_left _ _)

theorem no_axes (s : Shape ω) (ε δ : ℝ) (q : 0 ≤ p) :
    All 0 ω ε δ 1 ∧ Worst 0 ω ε δ p 1 ∧ size 0 ω ε δ p = 1 := by
  have w := flat s ((no_input 1 ε δ le_rfl).worst q)
  exact ⟨standard_all s (no_input 1 ε δ le_rfl),w,single_message w (fun _ x => x.one)⟩

theorem public_positive (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (dd : δ ≤ 1) (b : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Lottery (1+m) ω ε δ p) (rate m ω ε δ p) (factor m) := by
  obtain ⟨A,⟨_,f,_⟩,w⟩ := (short_positive s m u v d dd b e).1.2
  exact ⟨fun i a => (positive s m u v d dd b e).1.1 i (a.worst u.le d.le),
    A,f.lottery s,w⟩

theorem public_finite (s : Shape ω) (g : FiniteSlope ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) :
    Order (Lottery (1+m) ω ε 0 0) ((1/ε)^m) (scalarFactor m) := by
  obtain ⟨A,t,b⟩ := noiseless_project 1 m (le_refl 1) u v
  exact ⟨fun i a => (finite_zero s g m u v).1.1 i (a.worst u.le le_rfl),
    A,(flat_shared s (t.shared le_rfl)).lottery s,b.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem public_exception (s : Shape ω) (r : ℕ) (u : 0 < ε) (v : ε ≤ 1)
    (b : 0 < p) (e : p ≤ 1) :
    Short r ω ε 0 p 1 ∧ Lottery r ω ε 0 p 1 := by
  obtain ⟨P,t,z⟩ := Ray.finite_scalar r u v le_rfl b e
  exact ⟨⟨P,flat_shared s t,z.trans (by linarith)⟩,(flat_shared s t).lottery s⟩

end
end Channel.Modulus
