import Channel.Certified

/-! The exact failure count in Lemma 12. The inequality for integer
counts follows even from the real-valued failure certificate because
ceil(C/p)*p is strictly below C+1. -/
namespace Channel
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n k m r j M : ℕ} {L δ ε p R : ℝ}

theorem seed_tight (v : 0 < p) (e : p ≤ 1) (r j : ℕ) :
    p * seedCount r j p < (r.choose j:ℝ) + 1 := by
  have t := Nat.ceil_lt_add_one (by positivity : 0 ≤ (r.choose j:ℝ) / p)
  have f := mul_lt_mul_of_pos_left t v
  rw [mul_add,mul_div_cancel₀ _ v.ne',mul_one] at f
  exact f.trans_le (add_le_add le_rfl e)

theorem Shared.exact_count (v : 0 < p) (e : p ≤ 1)
    (b : Shared r k L ε δ p M (seedCount r j p)) :
    ∃ (F : Fin (seedCount r j p) → RealCode r k M L)
      (E : Fin (seedCount r j p) → Set (Vec r)),
      (∀ i, Legal (F i)) ∧ (∀ i, MeasurableSet (E i)) ∧
      (∀ i x, Cube x → x ∉ E i → (F i).Good ε δ x) ∧
      ∀ x, Cube x → (univ.filter (fun i => x ∈ E i)).card ≤ r.choose j := by
  obtain ⟨_,F,E,u,a,g,q⟩ := b
  refine ⟨F,E,u,a,g,fun x h => Nat.le_of_lt_succ ?_⟩
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_succ]
  exact (q x h).trans_lt (seed_tight v e r j)

theorem exact_seed_family (m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < n)
    (a : 1 ≤ n*ε) (d : 0 < δ) (c : 1 ≤ L) (y : 0 < p) (e : p ≤ 1)
    (w : 1 ≤ R) (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p) :
    ∃ (M : ℕ) (F : Fin (seedCount (k+m) j p) → RealCode (k+m) k M L)
      (E : Fin (seedCount (k+m) j p) → Set (Vec (k+m))),
      (M:ℝ)*R^(k-j+1) ≤ slackFactor k m j * ((n+1:ℝ)^m + R^(k-j+1)) ∧
      (∀ i, Legal (F i)) ∧ (∀ i, MeasurableSet (E i)) ∧
      (∀ i x, Cube x → x ∉ E i → (F i).Good ε δ x) ∧
      ∀ x, Cube x → (univ.filter (fun i => x ∈ E i)).card ≤ (k+m).choose j := by
  obtain ⟨M,h,b⟩ := lemma_twelve m u v z a d c y e w q t
  obtain ⟨F,E,g⟩ := h.exact_count y e
  exact ⟨M,F,E,b,g⟩

end
end Channel

