import Channel.PlainProgram

/-! The projection fallback works even with no analog outputs and
rounds through both closed noise endpoints. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

lemma bin_approx (v : 0 < n) (a : 1 ≤ n*ε) {x : Vec r} (h : Cube x) :
    Within ε x (fun i => (coarse n x i:ℝ)/n) := by
  intro i
  have g : (0:ℝ) < n := by positivity
  have j := (le_div_iff₀' g).mpr (show (n:ℝ)*(x i - ε) ≤ bin n (x i) from
    by linarith [bin_end n (x i)])
  have h' := (div_le_iff₀' g).mpr (bin_start n (h i).1)
  have f := pos_of_mul_pos_right (zero_lt_one.trans_le a) g.le
  unfold coarse
  exact ⟨by linarith,by linarith⟩

theorem plain_sound (k m : ℕ) (v : 0 < n) (a : 1 ≤ n*ε) (d : 0 < δ)
    (u : 1 ≤ L) (y : 0 ≤ p) :
    Sound (plainReal n k m (cycles n δ) δ) L ε δ p := by
  refine ⟨by decide,?_,?_,?_,plain_read _ _ _ _ _,?_,?_,?_⟩
  · intro _ _ g l
    exact g _
  · intro _ x z t _ _ h e l
    have := le_mul_of_one_le_left h u
    exact ⟨(e _).1.trans (add_le_add le_rfl this),(e _).2.trans (add_le_add le_rfl this)⟩
  · intro _
    refine from_signature (coarse_borel n) ?_
    intro x z eq
    exact congrArg (plainPack n k m _) eq
  · intro _
    simp [plainReal]
  · intro _ x g _ z e
    have f := plain_inverse (coarse_bound n g) (top_spec n d g e)
    simp only [plainReal,f]
    exact bin_approx v a g
  intro x _
  simpa [plainReal] using y

end Channel.Arithmetic
