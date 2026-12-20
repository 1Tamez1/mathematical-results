import Channel.ScalarSpacings

/-! Regularity beyond concavity. We allow a nonnegative nondecreasing
gauge tending to zero at zero. It need not dominate the identity or be
continuous at positive arguments. -/
namespace Channel.Modulus
open Set
open scoped Classical
noncomputable section

structure Gauge (ω : ℝ → ℝ) : Prop where
  zero : ω 0 = 0
  mono : MonotoneOn ω (Icc 0 1)
  small : ∀ a : ℝ, 0 < a → ∃ t ∈ Ioc (0:ℝ) 1, ω t < a

variable {ω : ℝ → ℝ} {a b c s t : ℝ}

lemma Shape.gauge (w : Shape ω) : Gauge ω := by
  refine ⟨w.zero,w.mono,?_⟩
  intro a u
  obtain ⟨t,v,q,h⟩ := w.small (half_pos u)
  exact ⟨t,⟨v,q⟩,h.trans_lt (half_lt_self u)⟩

namespace Gauge

def bottom (ω : ℝ → ℝ) := sInf (slope ω '' Ioc (0:ℝ) 1)
def scale (ω : ℝ → ℝ) := min 1 (bottom ω)
def line (ω : ℝ → ℝ) (t s : ℝ) := ω s + slope ω s * t
def envelope (ω : ℝ → ℝ) (t : ℝ) := sInf (line ω t '' Ioc (0:ℝ) 1)
def normalized (ω : ℝ → ℝ) (t : ℝ) :=
  if scale ω = 0 then t else envelope ω t / scale ω
def effective (ω : ℝ → ℝ) (δ : ℝ) :=
  if scale ω = 0 then 1 else min 1 (2 * δ / scale ω)

lemma segment : (Ioc (0:ℝ) 1).Nonempty := ⟨1,zero_lt_one,le_rfl⟩

lemma bottom_ge (h : ∀ s ∈ Ioc (0:ℝ) 1, a ≤ slope ω s) :
    a ≤ bottom ω := by
  refine le_csInf (segment.image _) ?_
  rintro _ ⟨s,v,rfl⟩
  exact h _ v

lemma envelope_ge (h : ∀ s ∈ Ioc (0:ℝ) 1, a ≤ line ω t s) :
    a ≤ envelope ω t := by
  refine le_csInf (segment.image _) ?_
  rintro _ ⟨s,v,rfl⟩
  exact h _ v

lemma nonneg (w : Gauge ω) (u : a ∈ Icc (0:ℝ) 1) : 0 ≤ ω a :=
  w.zero.ge.trans (w.mono ⟨le_rfl,zero_le_one⟩ u u.1)

lemma slope_nonneg (w : Gauge ω) (u : s ∈ Ioc (0:ℝ) 1) : 0 ≤ slope ω s :=
  div_nonneg (w.nonneg ⟨u.1.le,u.2⟩) u.1.le

lemma bottom_nonneg (w : Gauge ω) : 0 ≤ bottom ω :=
  bottom_ge (fun _ u => w.slope_nonneg u)

lemma scale_nonneg (w : Gauge ω) : 0 ≤ scale ω :=
  le_min zero_le_one w.bottom_nonneg

lemma scale_le (ω : ℝ → ℝ) : scale ω ≤ 1 := min_le_left _ _

lemma bottom_le (w : Gauge ω) (v : s ∈ Ioc (0:ℝ) 1) : bottom ω ≤ slope ω s := by
  refine csInf_le ⟨0,?_⟩ ⟨s,v,rfl⟩
  rintro _ ⟨a,u,rfl⟩
  exact w.slope_nonneg u

lemma line_nonneg (w : Gauge ω) (u : 0 ≤ t) (v : s ∈ Ioc (0:ℝ) 1) :
    0 ≤ line ω t s :=
  add_nonneg (w.nonneg ⟨v.1.le,v.2⟩) (mul_nonneg (w.slope_nonneg v) u)

lemma envelope_le (w : Gauge ω) (u : 0 ≤ t) (v : s ∈ Ioc (0:ℝ) 1) :
    envelope ω t ≤ line ω t s := by
  refine csInf_le ⟨0,?_⟩ ⟨s,v,rfl⟩
  rintro _ ⟨a,e,rfl⟩
  exact w.line_nonneg u e

lemma envelope_nonneg (w : Gauge ω) (u : 0 ≤ t) : 0 ≤ envelope ω t :=
  envelope_ge (fun _ e => w.line_nonneg u e)

lemma envelope_zero (w : Gauge ω) : envelope ω 0 = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (w.envelope_nonneg le_rfl)
  obtain ⟨s,v,g⟩ := w.small _ h
  have b := w.envelope_le (show (0:ℝ) ≤ 0 from le_rfl) v
  rw [line,mul_zero,add_zero] at b
  exact g.not_ge b

lemma twice (w : Gauge ω) (u : t ∈ Icc (0:ℝ) 1) : envelope ω t ≤ 2 * ω t := by
  rcases u.1.eq_or_lt with q|q
  · rw [← q,w.envelope_zero,w.zero,mul_zero]
  have g := w.envelope_le q.le (show t ∈ Ioc (0:ℝ) 1 from ⟨q,u.2⟩)
  rwa [line,slope,div_mul_cancel₀ _ q.ne',← two_mul] at g

lemma diameter (w : Gauge ω) (u : t ∈ Icc (0:ℝ) 1) : envelope ω t ≤ 2 * bottom ω := by
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply bottom_ge
  intro s v
  have i : ω s ≤ slope ω s := (le_div_iff₀ v.1).mpr
    (mul_le_of_le_one_right (w.nonneg ⟨v.1.le,v.2⟩) v.2)
  have f := w.envelope_le u.1 v
  unfold line at f
  linarith [mul_le_of_le_one_right (w.slope_nonneg v) u.2]

lemma floor_line (w : Gauge ω) (u : 0 ≤ t) : scale ω * t ≤ envelope ω t := by
  refine envelope_ge (fun s v => ?_)
  exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (w.bottom_le v)) u).trans
    (le_add_of_nonneg_left (w.nonneg ⟨v.1.le,v.2⟩))

lemma scale_one (a : ∀ t ∈ Icc (0:ℝ) 1, t ≤ ω t) : scale ω = 1 := by
  refine min_eq_left (bottom_ge (fun t v => ?_))
  exact (one_le_div v.1).mpr (a _ ⟨v.1.le,v.2⟩)

end Gauge
end
end Channel.Modulus
