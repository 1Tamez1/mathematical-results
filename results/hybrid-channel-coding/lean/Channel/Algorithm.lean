import Channel.MachinePrior

/-! An explicit optimum-order machine for all positive noise when k ≤ r.
At rational parameters the design, packet, seed, signal and decoder can
be evaluated without a choice function or an oracle for real numbers. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

open MeasureTheory

def steps (e : ℚ) : ℕ := ⌈1/e⌉₊

def choose (k m : ℕ) (l e d a : ℚ) : Design := plan (steps e) k m l d a

def compute (k m : ℕ) (l e d a : ℚ) :=
  program (steps e) k m d (choose k m l e d a)

noncomputable section

structure Guarantee (n k m : ℕ) (L ε δ p : ℝ) (v : Design) : Prop where
  valid : Sound (analog n k m δ v) L ε δ p
  prior : ∀ μ : Measure (Vec (k+m)), Prior μ → ∃ t, Pass (valid.code t) μ ε δ p
  length : p*seeds v ≤ overheadFactor k m
  upper : (messages n k m v:ℝ) ≤ overheadFactor k m*price k m (1/ε) L δ p
  lower : ∀ {M : ℕ} (C : RealCode (k+m) k M L), Pass C (uniform (k+m)) ε δ p →
    price k m (1/ε) L δ p ≤ overheadFactor k m*M

theorem real_algorithm (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) (b : 0 ≤ p) (e : p ≤ 1/2) :
    Guarantee (levels ε) k m L ε δ p (planReal (levels ε) k m L δ p) := by
  obtain ⟨z,a,_⟩ := levels_bounds h.tolerance v
  have t := e.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  obtain ⟨q,f⟩ := plan_sound k m z a h.positive h.slope b t
  exact ⟨q,q.pick,f.trans (factor_ge _ _),selected_upper k m h v b t,
    fun _ c => against_volume h v e c⟩

lemma steps_over (e : ℚ) : levels e = steps e := by
  rw [levels,steps,← ceil_over,Rat.cast_div,Rat.cast_one]

theorem algorithm (k m : ℕ) (l e d a : ℚ) (u : 1 ≤ l) (v : 0 < e) (g : e ≤ 1)
    (b : 0 < d) (c : d ≤ 1) (y : 0 ≤ a) (f : a ≤ 1/2) :
    Guarantee (steps e) k m l e d a (choose k m l e d a) ∧
    Refines (compute k m l e d a) (analog (steps e) k m d (choose k m l e d a)) ∧
    Executes (compute k m l e d a) e d a := by
  have h : RangeOK l e d := ⟨by exact_mod_cast u,by exact_mod_cast v,
    by exact_mod_cast b,by exact_mod_cast c⟩
  have s := real_algorithm k m h (by exact_mod_cast g)
    (show (0:ℝ) ≤ a by exact_mod_cast y)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr f)
  rw [steps_over,plan_over] at s
  have r := program_refines (steps e) k m d (choose k m l e d a)
  exact ⟨s,r,r.executes s.valid⟩

theorem Guarantee.competitive {v : Design} (g : Guarantee n k m L ε δ p v)
    {C : RealCode (k+m) k M L} (c : Pass C (uniform (k+m)) ε δ p) :
    (messages n k m v:ℝ) ≤ (overheadFactor k m)^2*M := by
  rw [pow_two,mul_assoc]
  exact g.upper.trans (mul_le_mul_of_nonneg_left (g.lower C c)
    (zero_le_one.trans (factor_one k m)))

end

end Channel.Arithmetic
