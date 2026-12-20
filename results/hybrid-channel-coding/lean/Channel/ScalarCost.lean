import Channel.ScalarMargins
import Channel.ModPublic

/-! The exact integer allowance b determines how many shifted axes
can be used. The remaining rate constraints are the original volume
and scalar modulation terms. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d m n P S : ℕ} {ε p δ : ℝ} {ω : ℝ → ℝ}

lemma scale_given {R : ℝ} (s : Shape ω) (z : 0 < n) (v : 0 < S) (u : 0 < ε) (e : ε ≤ 1)
    (a : (n:ℝ)*ε ≤ 2) (q : 0 < p) (h : p ≤ 1) (b : p*S ≤ 2*(m:ℝ)+1)
    (l : d ≤ m) (o : 0 ≤ δ) (H : (1/ε)^(1+m)*δ ≤ R)
    (Q : (1/ε)^m * (δ/ω (p*ε)) ≤ R) :
    δ * gain n d S ω * (1/ε)^(m-d) ≤ overhead m * R := by
  let N := 1/ε
  have f := scale_control s z v u e a q h b
  have y := s.pos (width_spec z v).1 (width_spec z v).2
  have t := mul_le_mul (level_count u e a l) f (by positivity) (by positivity)
  have g : N^m * δ * (3*N+bands m/ω (p*ε)) ≤ (3+bands m)*R := by
    rw [pow_add,pow_one] at H
    have E := mul_le_mul_of_nonneg_left Q
      (zero_le_one.trans (bands_one m))
    unfold N
    simp only [div_eq_mul_inv] at E H ⊢
    linarith
  calc
    _ ≤ 4*δ*(3^m*N^m*(3*N+bands m/ω (p*ε))) := by
      unfold gain N
      linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 4*δ)]
    _ = 4*3^m*(N^m*δ*(3*N+bands m/ω (p*ε))) := by ring
    _ ≤ _ := by
      rw [overhead,mul_assoc (4*3^m)]
      exact mul_le_mul_of_nonneg_left g (by positivity)

lemma scale_price (s : Shape ω) (z : 0 < n) (v : 0 < S) (u : 0 < ε) (e : ε ≤ 1)
    (a : (n:ℝ)*ε ≤ 2) (q : 0 < p) (h : p ≤ 1) (b : p*S ≤ 2*(m:ℝ)+1)
    (l : d ≤ m) (o : 0 ≤ δ) (w : δ ≤ ω (p*ε)) (P : ℕ) :
    δ * gain n d S ω * (1/ε)^(m-d) ≤ overhead m * fee m P ω ε δ p := by
  exact scale_given s z v u e a q h b l o (fee_volume _ _ _ _ _ _) (fee_thin _ _ w)

lemma packet_count (s : Shape ω) (z : 0 < n) (v : 0 < S) (u : 0 < ε) (e : ε ≤ 1)
    (a : (n:ℝ)*ε ≤ 2) (q : 0 < p) (h : p ≤ 1) (b : p*S ≤ 2*(m:ℝ)+1)
    (l : d = min m (Seed.allowance p P)) (o : 0 ≤ δ) (w : δ ≤ ω (p*ε)) :
    ((symbols (δ * gain n d S ω) * Digital.count (m-d) ε:ℕ):ℝ) ≤
      (1+10*overhead m) * fee m P ω ε δ p := by
  have t := gain_pos s z v d
  have k := scale_price s z v u e a q h b (show d ≤ m by omega) o w P
  have r : (1/ε)^(m-d) ≤ fee m P ω ε δ p := by
    rw [show m-d = m-Seed.allowance p P by omega]
    exact le_max_left _ _
  rw [Nat.cast_mul]
  refine (mul_le_mul (symbols_cost (mul_nonneg o t.le))
    (Seed.budget (m-d) u e) (by positivity) (by positivity)).trans ?_
  linarith

def cost (m : ℕ) := max (exactCost m) (1+10*overhead m)

lemma cost_one (m : ℕ) : 1 ≤ cost m := (exact_one _).trans (le_max_left _ _)

lemma choose_schedule (a : 0 < P) (o : 0 < min m (Seed.allowance p P))
    (q : 0 ≤ p) (h : p ≤ 1/2) :
    0 < p ∧ (min m (Seed.allowance p P):ℝ) ≤ p*P ∧
    ∃ S : ℕ, 0 < S ∧ 2*(min m (Seed.allowance p P):ℝ) ≤ p*S ∧ p*S ≤ 2*(m:ℝ)+1 := by
  have f := (Seed.allowance_spec a q (by linarith)).1
  have y : ((min m (Seed.allowance p P):ℕ):ℝ) ≤ p*P :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans f
  have Q : 0 < p := pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast o) y) (by positivity)
  have r : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨S,u,e,_,t⟩ := diagonal_spacing (L:=1) (Y:=0)
    (show 1 ≤ 2*(m:ℝ) by linarith) Q (by linarith) le_rfl (by simpa using Q.le)
  exact ⟨Q,by simpa using y,S,u,by simpa using
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
       (min_le_left m (Seed.allowance p P))) (by norm_num : (0:ℝ) ≤ 2)).trans e,t⟩

theorem upper_price (s : Shape ω) (m : ℕ) (a : 0 < P) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2) :
    ∃ M, Family (1+m) ω ε δ p M P ∧ (M:ℝ) ≤ cost m * fee m P ω ε δ p := by
  let d := min m (Seed.allowance p P)
  have H := zero_le_one.trans (fee_one m P ω ε δ p)
  by_cases y : d = 0 ∨ ω (p*ε) < δ
  · obtain ⟨M,⟨C,c⟩,b⟩ := (all_orders s m u e o v).2
    exact ⟨M,⟨a,fun _ => C,fun _ => ∅,fun _ => MeasurableSet.empty,
      fun _ x w _ => c x w,fun x _ => by simpa [hits] using mul_nonneg q (Nat.cast_nonneg (α:=ℝ) P)⟩,
      b.trans (mul_le_mul (le_max_left _ _) (fee_flat u e m P y q (by linarith) s)
        (by positivity) (zero_le_one.trans (cost_one _)))⟩
  have l : 0 < d := Nat.pos_of_ne_zero (fun r => y (Or.inl r))
  have w : δ ≤ ω (p*ε) := le_of_not_gt fun r => y (Or.inr r)
  obtain ⟨Q,t,S,b,j,B⟩ := choose_schedule a l q h
  obtain ⟨z,g,f⟩ := levels_bounds u e
  have A := append s u (m-d) (scheduled (δ:=δ) (p:=p) s z g b a l
    (by simpa only [d,Nat.cast_min] using t) (by simpa only [d,Nat.cast_min] using j))
  rw [show d+1+(m-d) = 1+m by unfold d; omega] at A
  exact ⟨_,A,(packet_count s z b u e f Q (by linarith) B (show d = min m (Seed.allowance p P) from rfl) o w).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) H)⟩

end
end Channel.Modulus.Seeded
