import Channel.Slopes

/-! Critical lengths of a binary staircase adapted to an arbitrary
admissible modulus. The choice at a given height need not be unique. -/
namespace Channel.Modulus
open MeasureTheory Filter Set
open scoped Classical Topology
noncomputable section

variable {ω : ℝ → ℝ} {a : ℝ}

def weight (n : ℕ) := (1 / (2:ℝ))^n

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
lemma weight_one (n : ℕ) : weight n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
lemma weight_next (n : ℕ) : 2 * weight (n+1) = weight n := by
  rw [weight,weight,pow_succ]; ring
lemma weight_total (n : ℕ) : (2:ℝ)^n * weight n = 1 := by
  rw [weight,← mul_pow]; norm_num

structure Lengths (ω : ℝ → ℝ) where
  d : ℕ → ℝ
  pos : ∀ n, 0 < d n
  bound : ∀ n, d n ≤ 1
  value : ∀ n, ω (d n) = weight n

theorem lengths_exist (s : Shape ω) : Nonempty (Lengths ω) := by
  have v (n : ℕ) : ∃ t, (0 < t ∧ t ≤ 1) ∧ ω t = weight n := by
    have e : weight n ∈ Icc (ω 0) (ω 1) :=
      ⟨s.zero.symm ▸ (weight_pos n).le,(weight_one n).trans (s.lower 1 ⟨zero_le_one,le_rfl⟩)⟩
    obtain ⟨t,h,u⟩ := intermediate_value_Icc zero_le_one s.cont e
    have p : 0 < t := h.1.lt_of_ne (by
      intro q
      rw [← q,s.zero] at u
      exact (weight_pos n).ne u)
    exact ⟨t,⟨p,h.2⟩,u⟩
  choose d b c using v
  exact ⟨d,fun n => (b n).1,fun n => (b n).2,c⟩

namespace Lengths

variable (A : Lengths ω) (s : Shape ω)

lemma mem (n : ℕ) : A.d n ∈ Icc (0:ℝ) 1 := ⟨(A.pos n).le,A.bound n⟩

include s

lemma half (n : ℕ) : 2 * A.d (n+1) ≤ A.d n := by
  have w : A.d (n+1) ≤ A.d n := by
    by_contra! h
    have t := s.mono (A.mem n) (A.mem (n+1)) h.le
    rw [A.value,A.value] at t
    linarith [weight_next n,weight_pos n]
  have b := s.chord (A.pos _).le w (A.bound n)
  rw [A.value,A.value,← weight_next n] at b
  apply le_of_mul_le_mul_left _ (weight_pos (n+1))
  linarith

lemma shrink : Tendsto A.d atTop (𝓝[>] 0) := by
  have g : Tendsto weight atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall A.pos⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun n => (A.pos n).le) (fun n => (s.lower _ (A.mem n)).trans_eq (A.value _))

lemma small_total (v : Steep ω) :
    Tendsto (fun n => (2:ℝ)^n * A.d n) atTop (𝓝 0) := by
  have f := (v.comp (A.shrink s)).inv_tendsto_atTop
  refine f.congr ?_
  intro n
  change (ω (A.d n) / A.d n)⁻¹ = _
  rw [A.value,inv_div,weight,one_div,inv_pow,div_inv_eq_mul,mul_comm]

lemma below (p : 0 < a) : ∃ n, A.d n < a := by
  exact (((A.shrink s).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds p)).exists

lemma scale (u : 0 < a) (v : a < A.d 0) :
    ∃ n, A.d (n+1) ≤ a ∧ a ≤ A.d n := by
  have w := A.below s u
  have e : Nat.find w ≠ 0 := by
    intro h
    have q := Nat.find_spec w
    rw [h] at q
    exact v.not_ge q.le
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero e
  have q := Nat.find_spec w
  rw [h] at q
  exact ⟨n,q.le,le_of_not_gt (Nat.find_min w (show n < Nat.find w by omega))⟩

end Lengths
end
end Channel.Modulus

