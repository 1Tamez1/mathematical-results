import Channel.SeedSchedule

/-! A deterministic projection handles the case of one analog degree
of freedom. For higher joint dimensions, use one continuous coordinate
and as many shifted axes as can be protected with b losses. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r k m P M b : ℕ} {L ε δ p : ℝ}

lemma direct (m : ℕ) (u : 0 < ε) (l : 1 ≤ L) (v : δ ≤ ε) :
    AllPoints (1+m) 1 L ε δ (Digital.count m ε) := by
  obtain ⟨f,g,h,a⟩ := Digital.labels m u
  let C : RealCode (1+m) 1 (Digital.count m ε) L := {
    analog := project 1 m
    bounded := fun hx i => hx (i.castAdd m)
    lip := by
      intro x y t _ _ p q i
      have e := le_mul_of_one_le_left p l
      exact ⟨(q _).1.trans (add_le_add le_rfl e),(q _).2.trans (add_le_add le_rfl e)⟩
    digital := fun x => f (fun i => x (i.natAdd 1))
    decode := fun j y => Fin.addCases y (g j) }
  refine ⟨C,⟨h.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (i.natAdd 1)),?_⟩,?_⟩
  · apply measurable_from_prod_countable_right
    intro w
    apply measurable_pi_lambda
    intro i
    cases i using Fin.addCases with
    | left i => simp only [Function.uncurry,C,Fin.addCases_left]; exact measurable_pi_apply i
    | right i => simp only [Function.uncurry,C,Fin.addCases_right]; exact measurable_const
  intro x hx z hz i
  cases i using Fin.addCases with
  | left i =>
    simp only [C,Fin.addCases_left]
    exact ⟨(hz i).1.trans (add_le_add le_rfl v),(hz i).2.trans (add_le_add le_rfl v)⟩
  | right i =>
    simp only [C,Fin.addCases_right]
    exact a (fun j => x (j.natAdd 1)) (fun _ => hx _) i

lemma common (P b : ℕ) (h : AllPoints r k L ε δ M) : Family r k P M b L ε δ := by
  obtain ⟨C,v,g⟩ := h
  exact ⟨fun _ => C,fun _ => ∅,fun _ => v,fun _ => MeasurableSet.empty,
    fun _ x w _ => g x w,by simp⟩

def noise (r k P b : ℕ) (ε : ℝ) :=
  step (levels ε) (min r ((b+1)*k) - 1) (P*k)*ε/4

lemma noise_spec (r b : ℕ) (a : 0 < P) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) :
    0 < noise r k P b ε ∧ noise r k P b ε ≤ ε := by
  obtain ⟨h,_,_⟩ := levels_bounds u e
  obtain ⟨y,z,_⟩ := step_spec h (min r ((b+1)*k) - 1) (Nat.mul_pos a o)
  unfold noise
  exact ⟨by positivity,by linarith [mul_le_of_le_one_left u.le z]⟩

lemma budget (m : ℕ) (u : 0 < ε) (e : ε ≤ 1) : (Digital.count m ε : ℝ) ≤ (1/ε)^m := by
  rw [Digital.count,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  have f : 1/(2*ε) = 1/ε/2 := by ring
  rcases le_total (1/ε) 2 with v|v
  · have w : ⌈1/(2*ε)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
    exact (show (⌈1/(2*ε)⌉₊:ℝ) ≤ 1 by exact_mod_cast w).trans ((one_le_div u).mpr e)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(2*ε))]

theorem upper (r b : ℕ) (a : 0 < P) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1)
    (l : 1 ≤ L) (w : δ ≤ noise r k P b ε) :
    ∃ M, Family r k P M b L ε δ ∧ M ≤ k*Digital.count (r-(b+1)*k) ε := by
  have B : 0 < (b+1)*k := by positivity
  have z : δ ≤ ε := w.trans (noise_spec r b a o u e).2
  rcases Nat.eq_zero_or_pos r with v|v
  · subst r
    exact ⟨1,common _ _ (no_input k _ _ l),Nat.mul_pos o (Digital.count_pos _ u)⟩
  let d := min r ((b+1)*k) - 1
  let m := r-(b+1)*k
  have eq : r = d+(m+1) := by unfold d m; omega
  rcases Nat.eq_zero_or_pos d with q|q
  · have y : r = 1+m := by omega
    have g := (direct m u l z).pad (k-1) (zero_le_one.trans l)
    rw [Nat.add_sub_of_le o] at g
    have t : AllPoints r k L ε δ (Digital.count m ε) := by rw [y]; exact g
    exact ⟨_,common _ _ t,Nat.le_mul_of_pos_left _ o⟩
  haveI : Nonempty (Fin d) := ⟨⟨0,q⟩⟩
  have c := schedule d m k P b a o (by unfold d; omega) u e l w
  rw [← eq] at c
  exact ⟨_,c,le_rfl⟩

lemma Family.shared (a : 0 < P) (f : Family r k P M b L ε δ) (q : (b:ℝ) ≤ p*P) :
    Shared r k L ε δ p M P := by
  obtain ⟨F,E,e,c,w,h⟩ := f
  exact ⟨a,F,E,e,c,w,fun x v => (Nat.cast_le.mpr (h x v)).trans q⟩

end
end Channel.Seed
