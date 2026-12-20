import Channel.Turn

/-! Explicit speed and volume margins guaranteeing one symbol with
strict dimension expansion. -/
namespace Channel.Roll
open Fold Presentation.Mesh MeasureTheory
noncomputable section

variable {r h k n Q : ℕ} {L ε δ T : ℝ}

lemma capacity (u : 0 < ε) (a : 0 < T) (v : T^(r+h) ≤ ε^r)
    (b : ((n:ℝ)+1)*ε ≤ T) (q : 1 ≤ T*Q) : (n+1)^r ≤ Q^h := by
  have p := (le_div_iff₀ u).mpr b
  have g : 1/T ≤ (Q:ℝ) := (div_le_iff₀' a).mpr q
  have f : (T/ε)^r ≤ (1/T)^h := by
    rw [div_pow,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_add]
    exact v
  exact_mod_cast ((pow_le_pow_left₀ (by positivity) p r).trans f).trans
    (pow_le_pow_left₀ (by positivity) g h)

def loss (r k : ℕ) := cost r * 8^(k-1)

lemma loss_one (r k : ℕ) : 1 ≤ loss r k :=
  one_le_mul_of_one_le_of_one_le (by unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) r])
    (one_le_pow₀ (by norm_num))

lemma allocate (u : 0 < ε) (v : ε ≤ 1) (x : ε ≤ δ)
    (f : loss r (r+h+1)*δ ≤ L*ε) (g : (loss r (r+h+1)*δ)^(r+h+1) ≤ ε^r) :
    ∃ n Q, Scheme r h n Q L δ ε := by
  let a := (8:ℝ)^(r+h)*δ
  have d := u.trans_le x
  have t : ε ≤ a := x.trans (le_mul_of_one_le_left d.le (one_le_pow₀ (by norm_num)))
  have e := u.trans_le t
  have p := cost_pos r
  have m : loss r (r+h+1)*δ = cost r*a := by
    rw [loss,Nat.add_sub_cancel,mul_assoc]
  rw [m] at f g
  have w : cost r*a ≤ 1 := by
    by_contra! h'
    exact (one_lt_pow₀ h' (Nat.succ_ne_zero (r+h))).not_ge
      (g.trans (pow_le_one₀ u.le v))
  obtain ⟨Q,q,y,z⟩ := choose_Q r e w
  let n := ⌈4*a/ε⌉₊
  have b : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have c : 4*a ≤ (n:ℝ)*ε := (div_le_iff₀ u).mp (Nat.le_ceil _)
  have l : (n:ℝ)*ε ≤ 5*a := by
    have h' : (n:ℝ) < 4*a/ε+1 := Nat.ceil_lt_add_one (by positivity)
    have h'' := (lt_div_iff₀ u).mp (show (n:ℝ)-1 < 4*a/ε by linarith)
    linarith
  refine ⟨n,Q,b,q,d,capacity (h:=h+1) u (by positivity) g ?_ z,?_,?_,?_⟩
  · unfold cost
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) e.le]
  · rwa [show 8^(r+h)*(4*δ) = 4*a by unfold a; ring]
  · apply le_of_mul_le_mul_right _ u
    refine le_trans ?_ f
    unfold cost
    linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ (r:ℝ)+1 by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) e.le]
  rwa [show 8^(r+h)*(4*δ) = 4*a by unfold a; ring]

theorem one_symbol (b : r < k) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1)
    (f : loss r k*δ ≤ L*ε) (g : (loss r k*δ)^k ≤ ε^r) :
    AllPoints r k L ε δ 1 := by
  rcases le_total δ ε with z|z
  · have t : AllPoints r r L ε δ 1 :=
      ⟨identityCode r l,⟨measurable_const,measurable_snd⟩,fun _ _ _ a i =>
        ⟨(a i).1.trans (add_le_add le_rfl z),(a i).2.trans (add_le_add le_rfl z)⟩⟩
    simpa only [Nat.add_sub_of_le b.le] using t.pad (k-r) (zero_le_one.trans l)
  obtain ⟨h,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt b)
  rw [show k = r+h+1 by omega] at g f ⊢
  obtain ⟨_,_,p⟩ := allocate u v z f g
  exact p.all

end
end Channel.Roll
