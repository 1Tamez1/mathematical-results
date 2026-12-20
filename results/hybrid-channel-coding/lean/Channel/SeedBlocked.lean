import Channel.Prescribed
import Channel.SeedCycle

/-! Exact blocked-channel formula with a prescribed uniform seed.
Rounding the success requirement per input is essential. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Digital
open scoped Classical
noncomputable section

variable {r k P M : ℕ} {L ε δ p : ℝ}

def effective (p : ℝ) (P : ℕ) := (allowance p P:ℝ)/P

lemma effective_bounds (a : 0 < P) (q : 0 ≤ p) : 0 ≤ effective p P ∧ effective p P ≤ p :=
  ⟨by unfold effective; positivity,
    (div_le_iff₀ (by positivity : 0 < (P:ℝ))).mpr (Nat.floor_le (by positivity))⟩

lemma Budget.effective (a : 0 < P)
    (h : Budget (coins P) r k L ε δ p M) :
    Budget (coins P) r k L ε δ (Seed.effective p P) M := by
  obtain ⟨F,v,c⟩ := h
  refine ⟨F,v,(public_iff a).mpr ?_⟩
  intro x hx
  have t := (public_iff a).mp c x hx
  rw [Seed.effective,div_mul_cancel₀ _ (by positivity : (P:ℝ) ≠ 0)]
  exact Nat.cast_le.mpr (Nat.le_floor t)

lemma rotation_upper (r k : ℕ) (δ : ℝ) (a : 0 < P) (l : 0 ≤ L)
    (u : 0 < ε) (q : 0 ≤ p) (e : p < 1) :
    Shared r k L ε δ p (codeSize r ε (effective p P)) P := by
  obtain ⟨f,g,h,t⟩ := labels r u
  obtain ⟨b,_,b'⟩ := allowance_spec a q e
  have A := count_pos r u
  haveI : NeZero (Digital.count r ε) := ⟨A.ne'⟩
  have w : 0 < (Digital.count r ε:ℝ) := by exact_mod_cast A
  obtain ⟨c,d⟩ := effective_bounds a q
  let M := codeSize r ε (effective p P)
  have m : 0 < M := Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr (d.trans_lt e)) w)
  have v : M ≤ Digital.count r ε := Nat.ceil_le.mpr (mul_le_of_le_one_left w.le (by linarith))
  have j : (P-allowance p P)*Digital.count r ε ≤ P*M := by
    have H := Nat.le_ceil ((1-effective p P)*(Digital.count r ε:ℝ))
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : allowance p P ≤ P)]
    have y : (P:ℝ)-allowance p P = P*(1-effective p P) := by
      rw [effective,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity : (P:ℝ) ≠ 0)]
    rw [y,mul_assoc]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  exact (circle k δ l m v h t j).shared a b

theorem exact_blocked (r k : ℕ) (a : 0 < P) (l : 0 ≤ L) (u : 0 < ε) (d : 0 ≤ δ)
    (q : 0 ≤ p) (e : p < 1) (v : k = 0 ∨ 1/2 ≤ δ) :
    size (coins P) r k L ε δ p = ⌈(1-⌊p*(P:ℝ)⌋₊/(P:ℝ))*(⌈1/(2*ε)⌉₊:ℝ)^r⌉₊ := by
  haveI := coins_prob a
  have w := of_shared (rotation_upper r k δ a l u q e) l
  have g : size (coins P) r k L ε δ p = codeSize r ε (effective p P) := by
    refine le_antisymm (min_le_code w) ?_
    exact blocked_lower u v (((min_spec ⟨_,w⟩).effective a).worst u.le d)
  simpa only [effective,allowance,codeSize,Digital.count,Nat.cast_pow] using g

end
end Channel.Seed
