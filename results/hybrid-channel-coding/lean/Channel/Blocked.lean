import Channel.Cyclic
import Channel.TestMinimum

/-! Exact cardinalities in the absence of an informative analog reading
and the coarse-accuracy regime. No asymptotic loss is needed. -/
namespace Channel
open Presentation.Mesh MeasureTheory Digital
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

lemma Digital.size_zero (r : ℕ) (ε : ℝ) : codeSize r ε 0 = Digital.count r ε := by
  simp [codeSize]

lemma Digital.all_upper (r k : ℕ) (δ : ℝ) (l : 0 ≤ L) (u : 0 < ε) :
    AllPoints r k L ε δ (Digital.count r ε) := by
  have w := exact_upper r k δ l u le_rfl zero_lt_one
  rw [size_zero] at w
  exact w.all_of_small (by simp)

theorem exact_digital (r k : ℕ) (l : 0 ≤ L) (u : 0 < ε) (d : 0 ≤ δ)
    (a : 0 ≤ p) (e : p < 1) (q : k = 0 ∨ 1/2 ≤ δ) :
    Mall r k L ε δ = ⌈1/(2*ε)⌉₊ ^ r ∧
    Mp r k L ε δ p = ⌈(1-p)*(⌈1/(2*ε)⌉₊:ℝ)^r⌉₊ ∧
    Mlot r k L ε δ p = Mp r k L ε δ p ∧
    Mpub r k L ε δ p = Mp r k L ε δ p := by
  have v := Digital.all_upper r k δ l u
  have w := exact_upper r k δ l u a e
  have g : Mall r k L ε δ = Digital.count r ε := by
    refine le_antisymm (min_le_code v) ?_
    rw [← size_zero]
    exact blocked_lower u q ((min_spec ⟨_,v⟩).worst le_rfl)
  have f : Mp r k L ε δ p = codeSize r ε p :=
    le_antisymm (min_le_code w.worst) (blocked_lower u q (min_spec ⟨_,w.worst⟩))
  have b := min_spec (Q:=FinitePublic r k L ε δ p) ⟨_,w.finite_public⟩
  have y := min_spec (Q:=Lottery r k L ε δ p) ⟨_,w.lottery l⟩
  have s : Mp r k L ε δ p ≤ Mlot r k L ε δ p := min_le_code (y.worst u.le d)
  have t : Mlot r k L ε δ p ≤ Mpub r k L ε δ p := min_le_code (b.lottery l)
  have j : Mpub r k L ε δ p ≤ Mp r k L ε δ p := f.symm ▸ min_le_code w.finite_public
  exact ⟨g,by simpa only [codeSize,Digital.count,Nat.cast_pow] using f,
    le_antisymm (t.trans j) s,le_antisymm j (s.trans t)⟩

lemma one_all_and_worst (g : AllPoints r k L ε δ 1) (a : 0 ≤ p) :
    Mall r k L ε δ = 1 ∧ Mp r k L ε δ p = 1 :=
  ⟨single_message g (fun _ q => q.one),single_message (g.worst a) (fun _ q => q.one)⟩

theorem coarse_exact (r k : ℕ) (δ : ℝ) (l : 0 ≤ L) (e : 1/2 ≤ ε) (a : 0 ≤ p) :
    Mall r k L ε δ = 1 ∧ Mp r k L ε δ p = 1 := by
  have u : 0 < ε := by linarith
  have t : ⌈1/(2*ε)⌉₊ = 1 := by
    refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.ceil_pos.mpr (by positivity))
    rw [Nat.cast_one,div_le_iff₀ (by positivity)]
    linarith
  apply one_all_and_worst _ a
  simpa only [Digital.count,t,one_pow] using Digital.all_upper r k δ l u

theorem identity_exact (b : r ≤ k) (l : 1 ≤ L) (e : δ ≤ ε) (a : 0 ≤ p) :
    Mall r k L ε δ = 1 ∧ Mp r k L ε δ p = 1 := by
  have g : AllPoints r r L ε δ 1 :=
    ⟨identityCode r l,⟨measurable_const,measurable_snd⟩,
      fun _ _ _ h i => ⟨(h i).1.trans (add_le_add le_rfl e),(h i).2.trans (add_le_add le_rfl e)⟩⟩
  apply one_all_and_worst _ a
  simpa only [Nat.add_sub_of_le b] using g.pad (k-r) (zero_le_one.trans l)

end
end Channel
