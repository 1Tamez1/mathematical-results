import Channel.BoxFaces

/-! Direct coboundary estimate in the unnormalized box norm. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r : ℕ}

lemma split_norm (f : Box n (r+1) → Bit) (h : ℕ) :
    boxNorm n (r+1) (h+1) (dual (grid n (r+1)) f) ≤
      mean (fun w : V n => boxNorm n r (h+1) (dual (grid n r) (slice f (atom (node w))))) +
      (mean (fun w : V n => mean (fun v : V n =>
        boxNorm n r h (dual (grid n r) (slice f (path v w))))) +
      (mean (fun w : V n => boxNorm n r h (slice f (atom (node w)))) +
       mean (fun v : V n => boxNorm n r h (slice f (atom (node v)))))) := by
  rw [boxNorm]
  simp only [dual_node]
  apply add_le_add le_rfl
  have t := mean_mono fun w => mean_mono fun v => dual_path_bound f v w h
  simpa only [mean_add,mean_const] using t

theorem box_coboundary (f : Box n r → Bit) (h : ℕ) :
    boxNorm n r (h+1) (dual (grid n r) f) ≤
      2 * ((r-h:ℕ):ℝ) * boxNorm n r h f := by
  induction r generalizing h with
  | zero => simp [boxNorm]
  | succ r ih =>
    by_cases b : r < h
    · rw [norm_above _ (show r+1 < h+1 by omega)]
      exact mul_nonneg (by positivity) (box_nonneg _ _)
    have t := mean_mono fun w : V n => ih (slice f (atom (node w))) h
    rw [mean_mul] at t
    refine (split_norm f h).trans ((add_le_add t le_rfl).trans ?_)
    cases h with
    | zero =>
      simp only [Nat.sub_zero,dual_bottom,mean_const,boxNorm,Nat.cast_succ]
      exact le_of_eq (by ring)
    | succ h =>
      have q := mean_mono fun w : V n => mean_mono fun v : V n => ih (slice f (path v w)) h
      simp only [mean_mul] at q
      refine (add_le_add le_rfl (add_le_add q le_rfl)).trans ?_
      rw [boxNorm,show r+1-(h+1) = r-h by omega,
        show r-h = r-(h+1)+1 by omega,Nat.cast_succ]
      exact le_of_eq (by ring)

end
end Channel.Overlap
