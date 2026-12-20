import Channel.ScalarGrid
import Channel.Rays

/-! Proposition 6 and the scalar zero-exception, zero-noise law, with
an explicit lower constant independent of the Lipschitz bound. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {m M : ℕ} {ε L : ℝ}

def scalarLoss (m : ℕ) := (8:ℝ)^m * (8*((m:ℝ)+2))

lemma scalarLoss_big (m : ℕ) : (8:ℝ)^m ≤ scalarLoss m := by
  apply le_mul_of_one_le_right (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma scalar_grid_scale (u : 0 < ε) (v : ε ≤ 1/8) :
    ∃ n : ℕ, 2*ε < 1 / (n+1:ℕ) ∧ 1/ε ≤ 8*((n+1:ℕ):ℝ) := by
  let n := ⌊1/ε / 8⌋₊
  have a : (n:ℝ) ≤ 1/ε / 8 := Nat.floor_le (by positivity)
  have f : 1/ε / 8 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,(lt_div_iff₀ (by positivity)).mpr ?_,by push_cast; linarith⟩
  have g := mul_le_mul_of_nonneg_right a u.le
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ u.ne'] at g
  push_cast
  linarith

theorem proposition_six {C : RealCode (1+m) 1 M L} (c : Pass C (uniform (1+m)) ε 0 0)
    (u : 0 < ε) (l : 0 ≤ L) : (1/ε)^m ≤ scalarLoss m * M := by
  rcases le_total ε (1/8) with v|v
  · obtain ⟨n,d,q⟩ := scalar_grid_scale u v
    have z := Scalar.scalar_grid c l d
    rw [add_comm 1 m,pow_succ] at z
    have g := Nat.le_of_mul_le_mul_right z (Nat.succ_pos n)
    have h : ((n+1:ℕ):ℝ)^m ≤ 8*((m:ℝ)+2)*M := by
      exact_mod_cast (show (n+1)^m ≤ 8*(m+2)*M by omega)
    refine (pow_le_pow_left₀ (by positivity) q m).trans ?_
    rw [mul_pow,scalarLoss,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have f : 1/ε ≤ 8 := (div_le_iff₀ u).mpr (by linarith)
  exact ((pow_le_pow_left₀ (by positivity) f m).trans (scalarLoss_big m)).trans
    (le_mul_of_one_le_right (by unfold scalarLoss; positivity) (code_one C))

def scalarFactor (m : ℕ) := max (scalarLoss m) (flatLoss 1 m)

theorem scalar_zero (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) :
    Order (Worst (1+m) 1 L ε 0 0) ((1/ε)^m) (scalarFactor m) ∧
    Order (fun M => ∃ C : RealCode (1+m) 1 M L, Pass C (uniform (1+m)) ε 0 0)
      ((1/ε)^m) (scalarFactor m) := by
  obtain ⟨A,c,b⟩ := noiseless_project 1 m l u v
  have w : (A:ℝ) ≤ scalarFactor m * (1/ε)^m :=
    b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have g (M) (h : ∃ C : RealCode (1+m) 1 M L, Pass C (uniform (1+m)) ε 0 0) :
      (1/ε)^m ≤ scalarFactor m * M := by
    obtain ⟨_,f⟩ := h
    exact (proposition_six f u (zero_le_one.trans l)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨⟨fun M h => g M (h _ (uniform_prior _)),A,c.worst le_rfl,w⟩,
    g,A,c.worst le_rfl _ (uniform_prior _),w⟩

end
end Channel
