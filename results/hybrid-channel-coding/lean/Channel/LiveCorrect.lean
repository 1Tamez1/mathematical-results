import Channel.LiveProgram

/-! Legal real operation on the full cube and direct execution on
rational data. There is no exceptional set of readings. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

theorem live_sound (v : 0 < j) (c : j ≤ k) (a : 1 ≤ n*ε)
    (b : Valid n B (k-j+1) k m (banks (k+m) j P) δ L)
    (z : 0 < P) (h : ((k+m).choose j:ℝ) ≤ p*P) :
    Sound (liveReal n B (k-j+1) k m j P δ) L ε δ p := by
  refine ⟨z,fun t => (b.device (route (k+m) j t)).bounded,
    fun t => (b.device (route (k+m) j t)).lip,live_tag _ _ _ _ _ _ _ _,
    live_read _ _ _ _ _ _ _ _,?_,?_,?_⟩
  · intro t
    simp only [liveReal,decide_eq_true_eq]
    exact busy_borel _ _ _ _
  · intro t x u g y e
    simp only [liveReal,decide_eq_false_iff_not] at g
    have d := (survivors (lt_of_not_ge g)).resolve_right (not_lt.mpr c)
    have w := b.good a _ u d y e
    simp only [Valid.device] at w
    unfold entry at w
    simpa only [send,liveReal,Equiv.symm_apply_apply] using w
  intro x _
  refine le_trans (Nat.cast_le.mpr ?_) h
  refine (card_le_card ?_).trans (route_count v (c.trans (Nat.le_add_right k m)) P n k x)
  intro t w
  exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true (mem_filter.mp w).2⟩

theorem live_rational (v : 0 < j) (c : j ≤ k) (t : 1 ≤ (n:ℚ)*e)
    (b : Valid n B (k-j+1) k m (banks (k+m) j P) d L)
    (z : 0 < P) (h : ((k+m).choose j:ℚ) ≤ a*P) :
    Executes (live n B (k-j+1) k m j P d) e d a :=
  (live_refines _ _ _ _ _ _ _ _).executes
    (live_sound v c (by exact_mod_cast t) b z (by exact_mod_cast h))

end Channel.Arithmetic
