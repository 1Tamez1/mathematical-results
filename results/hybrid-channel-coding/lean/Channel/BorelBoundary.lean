import Channel.LiteralFailure
import Channel.NonBorel

/-! Exact deterministic boundary for Borel measurability of the
actual failure set on the unit cube. In the high-dimensional witness
there is a Borel null certificate under volume as soon as r exceeds one. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {ε δ L : ℝ} {M k r : ℕ}

lemma inside_exact {C : RealCode r k M L} (c : Legal C) (l : 0 ≤ L)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (b : ∀ i y, Cube (C.decode i y)) (x : X r) :
    Good (inside C c l) ε δ x ↔ C.Good ε δ x.val := by
  rw [good_iff_add _ _ u d]
  simp only [Good,inside,project,clip_fixed (b _ _)]

lemma inside_fails {C : RealCode r k M L} (c : Legal C) (l : 0 ≤ L)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (b : ∀ i y, Cube (C.decode i y)) :
    Subtype.val '' (inside C c l).misses ε δ = Failure.actual C ε δ := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨y.property,fun t => h ((inside_exact c l u d b _).mpr t)⟩
  rintro ⟨v,h⟩
  exact ⟨⟨x,v⟩,fun g => h ((inside_exact c l u d b _).mp g),rfl⟩

theorem bad_code (a : 0 < r) (h : 3 ≤ k) (t : 1 ≤ L) (u : 0 < ε) (e : ε < 1)
    (d : 0 < δ) :
    ∃ C : Code r k (Digital.count r ε) L,
      ¬ MeasurableSet (C.misses ε δ) ∧
      (1 < r → ∃ E, MeasurableSet E ∧ volumeLaw r E = 0 ∧ ∀ x, x ∉ E → Good C ε δ x) := by
  obtain ⟨C,c,b,q,v⟩ := Failure.counterexample a h t u e d
  have l := zero_le_one.trans t
  refine ⟨inside C c l,fun g => q ?_,fun m => ?_⟩
  · rw [← inside_fails c l u.le d.le b]
    exact (MeasurableEmbedding.subtype_coe (box_measurable r)).measurableSet_image' g
  obtain ⟨_,E,w,f,j⟩ := v m
  haveI := (uniform_prior r).1
  have Z : uniform r E = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm f measureReal_nonneg)
  refine ⟨Subtype.val ⁻¹' E,measurable_subtype_coe w,?_,
    fun x hx => inside_good C c l u.le d.le (j x.val x.property hx)⟩
  rw [← Measure.map_apply measurable_subtype_coe w,volumeLaw,val_project (uniform_prior r)]
  exact Z

theorem borel_iff (r k : ℕ) (t : 1 ≤ L) (u : 0 < ε) (e : ε < 1) (d : 0 ≤ δ) :
    (∀ M, ∀ C : Code r k M L, MeasurableSet (C.misses ε δ)) ↔
      r = 0 ∨ δ = 0 ∨ k ≤ 2 := by
  constructor
  · intro w
    by_contra! h
    obtain ⟨C,b,_⟩ := bad_code (Nat.pos_of_ne_zero h.1) h.2.2 t u e (lt_of_le_of_ne d
      (Ne.symm h.2.1))
    exact b (w _ C)
  rintro (rfl|rfl|h) M C
  · exact (Set.to_countable _).measurableSet
  · exact C.zero (zero_le_one.trans t) ε
  rcases d.eq_or_lt with q|q
  · subst δ
    exact C.zero (zero_le_one.trans t) ε
  exact C.small (zero_le_one.trans t) u.le q h

end
end Channel.Domain
