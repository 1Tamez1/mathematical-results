import Channel.DirectDecode

/-! The decoder reads its data by interpolation. The only dependence on
the received real vector is through the countable vector of floors. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {B s k m n S : ℕ} {δ ε : ℝ} {x : Vec (k+m)}

def entry (n B s k m : ℕ) (tag : Fin (count n B s k m)) (z : Fin k → ℤ) : Vec (k+m) :=
  fun i => (direct ((Fintype.equivFinOfCardEq (data_card n B s k m)).symm tag) z i:ℝ) / n

lemma decoded (s : ℕ) (b : 0 < B) (f : 0 < n) (d : 0 < δ) (a : 1 ≤ n*ε)
    (h : Bank S (k+m)) (v : Cube x) (t : s ≤ (erased n k h x)ᶜ.card)
    (z : Vec k) (e : Within δ (signal n B s (4*δ) h x) z) :
    Within ε x (entry n B s k m (send n B s k m h x) (reading δ z)) := by
  have w := direct_eq b (fits n s b d h v e) t
  rw [saved n h v] at w
  intro i
  simp only [entry,send,Equiv.symm_apply_apply,w,coarse]
  have g : (0:ℝ) < n := by positivity
  have j := (le_div_iff₀' g).mpr (show (n:ℝ)*(x i - ε) ≤ bin n (x i) from
    by linarith [bin_end n (x i)])
  have h' := (div_le_iff₀' g).mpr (bin_start n (v i).1)
  exact ⟨by linarith,by linarith⟩

end
end Channel.Evaluation
