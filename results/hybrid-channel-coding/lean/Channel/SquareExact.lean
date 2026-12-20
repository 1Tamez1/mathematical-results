import Channel.SquareBarrier

/-! Exact scalar zero-risk rounding. Every two-dimensional square
supplies an interval's worth of messages, even after deleting a null
set. In dimension two this matches the exact projection upper bound. -/
namespace Channel.Square
open Finset MeasureTheory Presentation.Mesh Channel.Scalar
open scoped Classical
noncomputable section

variable {q r n M : ℕ} {u : Vec r} {ε L δ : ℝ} {C : RealCode r 1 M L}

lemma scale {a : ℕ} (w : (a:ℝ)*(2*ε) < 1) :
    ∃ b : ℕ, 2*ε < (b:ℝ)/(a*b+1:ℕ) := by
  obtain ⟨b,h⟩ := exists_nat_gt (2*ε/(1-a*(2*ε)))
  rw [div_lt_iff₀ (sub_pos.mpr w)] at h
  refine ⟨b,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  push_cast
  linarith

lemma spacing {a b : ℕ} (z : ℝ) (w : 2*ε < (b:ℝ)/(a*b+1:ℕ)) :
    Wide (fun i : Fin (a+1) => z + ((i.val*b:ℕ):ℝ)/(a*b+1:ℕ)) ε := by
  intro i j h
  have t : i.val*b+b ≤ j.val*b :=
    (Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ h)
  have f := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr t)
    (Nat.cast_nonneg (α:=ℝ) (a*b+1))
  rw [Nat.cast_add,add_div] at f
  linarith

def grid (m : ℕ) {a b : ℕ} (w : 2*ε < (b:ℝ)/(a*b+1:ℕ)) (u : Vec (m+2)) :
    ArrayGrid (m+2) (a*b) (a+1) u ε :=
  let pos (i : Fin (a+1)) : Fin (a*b+1) :=
    ⟨i.val*b,Nat.lt_succ_of_le (Nat.mul_le_mul_right b (Nat.lt_succ_iff.mp i.isLt))⟩
  let j := Fin.succ (0:Fin (m+1))
  { rows := 0
    cols := j
    site := fun t => Fin.cases (pos t.1) (Fin.cases (pos t.2) (fun _ => 0))
    rowAt := fun i => u 0 + ((i.val*b:ℕ):ℝ)/(a*b+1:ℕ)
    colAt := fun i => u j + ((i.val*b:ℕ):ℝ)/(a*b+1:ℕ)
    rowWide := spacing _ w
    colWide := spacing _ w
    rowVal := fun _ => rfl
    colVal := fun _ => rfl }

theorem uniform_code (s : 2 ≤ r) (c : Pass C (uniform r) ε 0 0)
    (l : 0 ≤ L) (t : 0 < ε) : ⌈1/(2*ε)⌉₊ ≤ M := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le s
  rw [Nat.add_comm] at e
  subst r
  haveI := (uniform_prior (m+2)).1
  obtain ⟨_,B,hB,f,g⟩ := c
  have v : uniform (m+2) B = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm f measureReal_nonneg)
  rw [Channel.uniform,Measure.restrict_apply hB] at v
  let E := B ∩ little 0 (m+2)
  have h (x) (hx : x ∈ little 0 (m+2)) (z : x ∉ E) : C.Good ε 0 x :=
    g x (unit_cube hx) (fun u => z ⟨u,hx⟩)
  obtain ⟨a,e,w,_⟩ := Digital.tune t
  obtain ⟨b,d⟩ := scale w
  obtain ⟨u,z,p,q⟩ := translate_grid (a*b) (hB.inter (little_borel _ _)) v
  rw [← e]
  exact scalar_cut (grid m d u) t.le l (Nat.succ_pos a) z h p q

theorem two_dimensions (l : 1 ≤ L) (t : 0 < ε) (d : 0 ≤ δ) (e : δ ≤ ε) :
    Mall 2 1 L ε δ = ⌈1/(2*ε)⌉₊ ∧ Mp 2 1 L ε δ 0 = ⌈1/(2*ε)⌉₊ ∧
      minimum (UniformBudget 2 1 L ε δ 0) = ⌈1/(2*ε)⌉₊ := by
  obtain ⟨a,h⟩ := Crossing.codimension_one 1 l t d e
  refine ⟨a,?_⟩
  rcases d.eq_or_lt with q|q
  · subst δ
    have v : AllPoints 2 1 L ε 0 ⌈1/(2*ε)⌉₊ := by
      simpa [Digital.count] using Crossing.projection 1 1 l t t.le
    have b := v.worst (le_refl 0)
    have j : UniformBudget 2 1 L ε 0 0 ⌈1/(2*ε)⌉₊ := b _ (uniform_prior _)
    have g : ⌈1/(2*ε)⌉₊ ≤ minimum (UniformBudget 2 1 L ε 0 0) := by
      obtain ⟨A,p⟩ := min_spec ⟨_,j⟩
      exact uniform_code le_rfl p (zero_le_one.trans l) t
    exact ⟨le_antisymm (min_le_code b)
      (g.trans (min_le_code (show UniformBudget 2 1 L ε 0 0 _ from
        (min_spec ⟨_,b⟩) _ (uniform_prior _)))),le_antisymm (min_le_code j) g⟩
  exact h q

end
end Channel.Square
