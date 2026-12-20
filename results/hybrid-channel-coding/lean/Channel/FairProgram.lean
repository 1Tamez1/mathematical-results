import Channel.FairMachine

/-! Any sufficiently long fixed-length binary string or sufficiently
large uniform alphabet can drive the optimum-order arithmetic program. -/
namespace Channel.Arithmetic
open Presentation.Mesh MeasureTheory Domain

variable {b n r k m M P Q : ℕ} {L ε δ p : ℝ} {e d a : ℚ}

def fromBits (b k m : ℕ) (l e d a : ℚ)
    (v : 0 < seeds (choose k m l e d (a/2))) :=
  (compute k m l e d (a/2)).cycle v (2^b)

noncomputable section

structure ProgramBound (k m Q n : ℕ) (L ε δ p : ℝ) (v : Design) (z : 0 < seeds v) : Prop where
  valid : Sound ((analog n k m δ v).cycle z Q) L ε δ p
  upper : (messages n k m v:ℝ) ≤ overheadFactor k m * 2^k * price k m (1/ε) L δ p
  lower : ∀ {M : ℕ} (C : RealCode (k+m) k M L), Pass C (uniform (k+m)) ε δ p →
    price k m (1/ε) L δ p ≤ overheadFactor k m*M

theorem real_fixed (k m : ℕ) (h : RangeOK L ε δ) (e : ε ≤ 1) (t : 0 ≤ p) (a : p ≤ 1/2)
    (u : 0 < Q) (w : p = 0 ∨ (seedCap (k+m) k:ℝ) ≤ p*Q) :
    let v := planReal (levels ε) k m L δ (p/2)
    ∃ z, ProgramBound k m Q (levels ε) L ε δ p v z := by
  have g := real_algorithm k m h e (show 0 ≤ p/2 by positivity) ((half_le_self t).trans a)
  refine ⟨g.valid.pos,g.valid.cycle (menu_plan _ _ _ _ _ _) t
    (a.trans (by norm_num)) u w,?_,fun c => against_volume h e a⟩
  have b : price k m (1/ε) L δ (p/2) ≤ 2^k * price k m (1/ε) L δ p := by
    rcases t.eq_or_lt with q|q
    · subst p
      rw [zero_div]
      exact le_mul_of_one_le_left (zero_le_one.trans (price_one _ _ _ _ _ _)) (one_le_pow₀ (by norm_num))
    exact price_risk _ _ (one_div_nonneg.mpr h.tolerance.le) (zero_lt_one.trans_le h.slope)
      h.positive.le q (half_pos q) (by norm_num) (by linarith)
  rw [mul_assoc]
  exact g.upper.trans (mul_le_mul_of_nonneg_left b (zero_le_one.trans (factor_one k m)))

theorem real_bits (b k m : ℕ) (h : RangeOK L ε δ) (e : ε ≤ 1) (t : 0 ≤ p) (a : p ≤ 1/2)
    (w : p = 0 ∨ ceilLog (seedCap (k+m) k/p) ≤ b) :
    let v := planReal (levels ε) k m L δ (p/2)
    ∃ z, ProgramBound k m (2^b) (levels ε) L ε δ p v z ∧
      PrivateWith (fair b) (k+m) k L ε δ p (messages (levels ε) k m v) := by
  obtain ⟨z,g⟩ := real_fixed k m h e t a (by positivity) (binary_budget t w)
  exact ⟨z,g,g.valid.binary_private (zero_le_one.trans h.slope) h.tolerance.le h.positive.le⟩

theorem algorithm_bits (b k m : ℕ) (l e d a : ℚ) (u : 1 ≤ l) (v : 0 < e) (g : e ≤ 1)
    (y : 0 < d) (c : d ≤ 1) (t : 0 ≤ a) (f : a ≤ 1/2)
    (w : a = 0 ∨ (seedCap (k+m) k:ℚ) ≤ a*2^b) :
    let x := choose k m l e d (a/2)
    ∃ z, ProgramBound k m (2^b) (steps e) l e d a x z ∧
      Refines (fromBits b k m l e d a z) ((analog (steps e) k m d x).cycle z (2^b)) ∧
      Executes (fromBits b k m l e d a z) e d a := by
  have h : RangeOK l e d := ⟨by exact_mod_cast u,by exact_mod_cast v,
    by exact_mod_cast y,by exact_mod_cast c⟩
  have s := real_fixed k m h (by exact_mod_cast g)
    (show (0:ℝ) ≤ a by exact_mod_cast t)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr f)
    (by positivity : 0 < (2:ℕ)^b)
    (by rcases w with rfl|w
        · exact Or.inl (by simp)
        exact Or.inr (by exact_mod_cast w))
  dsimp only at s
  rw [steps_over,show (a:ℝ)/2 = (↑(a/2:ℚ):ℝ) by push_cast; rfl,plan_over] at s
  obtain ⟨z,hx⟩ := s
  have m := (program_refines (steps e) k m d (choose k m l e d (a/2))).cycle z (2^b)
  exact ⟨z,hx,m,m.executes hx.valid⟩

end
end Channel.Arithmetic
