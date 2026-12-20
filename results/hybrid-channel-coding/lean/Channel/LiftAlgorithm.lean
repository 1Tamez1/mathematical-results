import Channel.LiftProgram

/-! An all-points explicit solution of the expansion regime. Its
message count is within a factor depending only on the dimensions of
every budget that passes the uniform law with risk at most one half. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

def compute (r h : ℕ) (l e d : ℚ) :=
  code (steps e) r h (turns (steps e) r h l d) l d

noncomputable section

structure Guarantee (n r h u : ℕ) (L ε δ : ℝ) : Prop where
  valid : Sound (code n r h u L δ) L ε δ 0
  entire : ∀ t, Entire (valid.code t) ε δ
  upper : (size r h u:ℝ) ≤ loss r h * allPrice r (r+h) (1/ε) L δ
  lower : ∀ {M : ℕ} (C : RealCode r (r+h) M L) {p : ℝ}, p ≤ 1/2 →
    Pass C (uniform r) ε δ p → allPrice r (r+h) (1/ε) L δ ≤ loss r h * M

theorem real_algorithm (r h : ℕ) (g : RangeOK L ε δ) (e : ε ≤ 1) :
    Guarantee (levels ε) r h (turns (levels ε) r h L δ) L ε δ := by
  obtain ⟨z,a,_⟩ := levels_bounds g.tolerance e
  have b := sound r h g.slope g.positive z a
  refine ⟨b,b.entire,upper _ _ g.positive g.slope g.tolerance e,?_⟩
  intro M C p hp t
  obtain ⟨G,y⟩ := t.uniform_reliable (meshN (r+h) L ε δ)
  exact (expansion_lower g hp y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem algorithm (r h : ℕ) (l e d : ℚ) (u : 1 ≤ l) (v : 0 < e) (g : e ≤ 1)
    (b : 0 < d) (c : d ≤ 1) :
    Guarantee (steps e) r h (turns (steps e) r h l d) l e d ∧
    Refines (Unroll.compute r h l e d)
      (code (steps e) r h (turns (steps e) r h l d) (l:ℝ) (d:ℝ)) ∧
    Executes (Unroll.compute r h l e d) e d 0 := by
  have h' : RangeOK l e d := ⟨by exact_mod_cast u,by exact_mod_cast v,
    by exact_mod_cast b,by exact_mod_cast c⟩
  have z := real_algorithm r h h' (by exact_mod_cast g)
  rw [steps_over,turns_over] at z
  have f := code_refines (steps e) r h (turns (steps e) r h l d) l d
  exact ⟨z,f,f.executes (by rw [Rat.cast_zero]; exact z.valid)⟩

theorem Guarantee.competitive (g : Guarantee n r h u L ε δ)
    {C : RealCode r (r+h) M L} (t : p ≤ 1/2) (c : Pass C (uniform r) ε δ p) :
    (size r h u:ℝ) ≤ (loss r h)^2*M := by
  rw [pow_two,mul_assoc]
  exact g.upper.trans (mul_le_mul_of_nonneg_left (g.lower C t c)
    (zero_le_one.trans (loss_one r h)))

end

end Channel.Unroll
