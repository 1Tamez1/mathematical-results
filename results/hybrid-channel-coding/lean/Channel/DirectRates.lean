import Channel.DirectCost
import Channel.BoxWindow
import Channel.Positive

/-! A complete second route to the two-sided exceptional rate. It keeps
the same numerical constants and uses the original testing resolution,
while replacing the source-side overlap theorem by the direct box proof. -/
namespace Channel.Cubical
open Presentation.Mesh MeasureTheory
noncomputable section

variable {k m M : ℕ} {L ε δ p : ℝ} {C : RealCode (k+m) k M L}

theorem opportunity (C : RealCode (k+m) k M L) (h : RangeOK L ε δ) (e : p ≤ 1/2)
    (u : δ ≤ ε) (g : C.Reliable (meshN k L ε δ) ε δ p) :
    Opportunity k m M L ε δ p := by
  obtain ⟨A,z⟩ := C.discrete (h.scales k) g
  have v := Overlap.window_via A (fun s a => direct_converse A s a) (Nat.le_add_right k m)
  exact Overlap.from_encoder A v (h.resolution k) (h.samples k u)
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (h.extent k)) h.tolerance z e

theorem lower (C : RealCode (k+m) k M L) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (e : p ≤ 1/2) (g : C.Reliable (meshN k L ε δ) ε δ p) :
    price k m (1/ε) L δ p ≤ lowerLoss k m * M := by
  have l := h.tolerance
  have u := zero_lt_one.trans_le h.slope
  have f := (lower_floor C h e g).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ (credit k m)) (Nat.cast_nonneg (α:=ℝ) M))
  rcases le_total ε δ with d|d
  · have j : 1 ≤ 1/ε * δ := by rw [one_div,le_inv_mul_iff₀ l,mul_one]; exact d
    rwa [price_high _ _ _ _ (by positivity) j]
  have z := (opportunity C h e d g).fund l v (levels_bounds l v).2.2 h.positive u
  have y := funded_lower z u h.positive (by positivity) (level_control l v).2.1
  exact max_le f (y.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem positive (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (b : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Worst (k+m) k L ε δ p) (price k m (1/ε) L δ p) (loss k m) ∧
    Order (fun M => ∃ C : RealCode (k+m) k M L, Pass C (uniform (k+m)) ε δ p)
      (price k m (1/ε) L δ p) (loss k m) := by
  obtain ⟨A,P,f,_,t⟩ := Channel.upper k m h v b (e.trans (by norm_num))
  have g : ∀ M, (∃ C : RealCode (k+m) k M L, Pass C (uniform (k+m)) ε δ p) →
      price k m (1/ε) L δ p ≤ loss k m * M := by
    rintro M ⟨C,c⟩
    obtain ⟨G,y⟩ := c.uniform_reliable (meshN k L ε δ)
    exact (lower G h v e y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨⟨fun _ a => g _ (a _ (uniform_prior _)),A,f.worst,t⟩,
    g,A,f.worst _ (uniform_prior _),t⟩

end
end Channel.Cubical
