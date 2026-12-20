import Channel.ScalarCross

/-! A finite obstruction at zero noise. One binary cut forces many
transverse lines, unless a single value already forces many messages. -/
namespace Channel.Scalar
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r n q M : ℕ} {u : Vec r} {E : Set (Vec r)}
  {ε L : ℝ} {C : RealCode r 1 M L}

lemma ties (z : ∀ a : Grid r q, C.Good ε 0 (vertex u a))
    (d : 2*ε < 1 / (q:ℝ)) (t : ℝ) :
    (univ.filter (fun a : Grid r q => value C (vertex u a) = t)).card ≤ M := by
  conv_rhs => rw [← Fintype.card_fin M,← card_univ]
  refine card_le_card_of_injOn (fun a => C.digital (vertex u a)) (fun _ _ => mem_univ _) ?_
  intro a ha b hb e
  have v := indistinguishable (z a) (z b)
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  exact funext fun i => separated d (v i).1 (v i).2

def below (q : ℕ) (C : RealCode r 1 M L) (u : Vec r) (t : ℝ) :=
  univ.filter (fun a : Grid r q => value C (vertex u a) < t)

lemma crossing_bound (l : 0 ≤ L) (v : u ∈ little n r)
    (h : ∀ x ∈ little 0 r, x ∉ E → C.Good ε 0 x) (t : ℝ)
    (w : ∀ a b : Grid r (n+1), t ∉ badLevels C E u a b)
    (d : 2*ε < 1 / (n+1:ℕ)) (i : Fin r) :
    (boundary (below (n+1) C u t) i).card ≤ M * (n+1) := by
  let W := boundary (below (n+1) C u t) i
  have existsx (a : Grid r (n+1)) :
      ∃ x : Vec r, a ∈ W → C.Good ε 0 x ∧ value C x = t ∧
        ∀ j, j ≠ i → x j = vertex u a j := by
    by_cases b : a ∈ W
    · obtain ⟨g,y,hy,f⟩ := mem_filter.mp b
      have ey : t ≤ value C (vertex u y) :=
        le_of_not_gt (fun z => hy (mem_filter.mpr ⟨mem_univ _,z⟩))
      obtain ⟨x,hx,c,s⟩ := good_crossing l v h (w a y) (mem_filter.mp g).2 ey
      exact ⟨x,fun _ => ⟨hx,c,fun j ne => s j (f j ne)⟩⟩
    exact ⟨0,fun c => (b c).elim⟩
  let x (a : Grid r (n+1)) := Classical.choose (existsx a)
  let tag (a : Grid r (n+1)) := (C.digital (x a),a i)
  have size : (univ : Finset (Fin M × Fin (n+1))).card = M * (n+1) := by simp
  rw [← size]
  apply card_le_card_of_injOn tag (fun _ _ => mem_univ _)
  intro a ha b hb e
  obtain ⟨va,ta,fa⟩ := Classical.choose_spec (existsx a) ha
  obtain ⟨vb,tb,fb⟩ := Classical.choose_spec (existsx b) hb
  have s := indistinguishable va vb (ta.trans tb.symm) (congrArg Prod.fst e)
  funext j
  by_cases ne : j = i
  · rw [ne]
    exact congrArg Prod.snd e
  have y := s j
  rw [fa j ne,fb j ne] at y
  exact separated d y.1 y.2

theorem scalar_grid {C : RealCode r 1 M L} (c : Pass C (uniform r) ε 0 0)
    (l : 0 ≤ L) (d : 2*ε < 1 / (n+1:ℕ)) :
    (n+1)^r ≤ 8*(r+1)*M*(n+1) := by
  haveI := (uniform_prior r).1
  obtain ⟨_,B,hB,f,g⟩ := c
  have e : uniform r B = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm f measureReal_nonneg)
  rw [Channel.uniform,Measure.restrict_apply hB] at e
  let E := B ∩ little 0 r
  have h (x) (hx : x ∈ little 0 r) (z : x ∉ E) : C.Good ε 0 x :=
    g x (unit_cube hx) (fun u => z ⟨u,hx⟩)
  obtain ⟨u,v,G,W⟩ := translate_grid n (hB.inter (little_borel _ _)) e
  let Z := ⋃ a : Grid r (n+1), ⋃ b : Grid r (n+1), badLevels C E u a b
  have hz : volume Z = 0 := measure_iUnion_null (fun a =>
    measure_iUnion_null (fun b => chord_null C l v (W a b)))
  have a (x : Grid r (n+1)) := h _ (vertex_in v) (G x)
  have num : Fintype.card (Grid r (n+1)) = (n+1)^r := by simp [Grid]
  rw [← num]
  rcases finite_cut _ Z hz (ties a d) with t|⟨t,z,s,y⟩
  · refine t.trans ?_
    have f : 4 ≤ 8*(r+1) := by omega
    exact (Nat.mul_le_mul_right M f).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have w (a b : Grid r (n+1)) : t ∉ badLevels C E u a b :=
    fun r => z (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,r⟩⟩)
  exact (cut_lower (below (n+1) C u t) s y (crossing_bound l v h t w d)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 8 (Nat.le_succ r))))

end
end Channel.Scalar
