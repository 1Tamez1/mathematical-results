import Channel.BorelBoundary
import Channel.NullSlice

/-! A non-Borel failure set is possible with every positive alphabet size.
With ordinary midpoint labels one can arrange a Borel null exception
for any given finite law, even on an interval. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {ε δ L : ℝ} {M k r : ℕ}

open Failure

theorem bad_for_law (p : 0 < r) (h : 3 ≤ k) (t : 1 ≤ L) (u : 0 < ε) (e : ε < 1)
    (d : 0 < δ) (ν : Measure (X r)) [IsFiniteMeasure ν] :
    ∃ (C : Code r k (Digital.count r ε) L) (E : Set (X r)),
      ¬ MeasurableSet (C.misses ε δ) ∧ MeasurableSet E ∧
        ν E = 0 ∧ ∀ x, x ∉ E → Good C ε δ x := by
  let f (x : X r) := x.val (first p)
  have fB : Measurable f := (measurable_pi_apply _).comp measurable_subtype_coe
  obtain ⟨T,B,m,a,z,b,g,v⟩ := null_rectangle (by linarith : 0 < (1-ε)/2) d (ν.map f)
  obtain ⟨C,c,w,q,j⟩ := encode_projection p h t u e m b v
  have l := zero_le_one.trans t
  refine ⟨inside C c l,f ⁻¹' B,fun H => q ?_,fB a,?_,?_⟩
  · rw [← inside_fails c l u.le d.le w]
    exact (MeasurableEmbedding.subtype_coe (box_measurable r)).measurableSet_image' H
  · rwa [Measure.map_apply fB a] at z
  intro x hx
  refine inside_good C c l u.le d.le (by_contra fun y => hx ?_)
  have bad : x.val ∈ actual C ε δ := ⟨x.property,y⟩
  rw [j] at bad
  exact g bad.2.2

lemma bad_fixed (p : 0 < r) (h : 3 ≤ k) (t : 1 ≤ L) (u : 0 < ε) (e : ε < 1)
    (d : 0 < δ) (z : 0 < M) :
    ∃ C : Code r k M L, ¬ MeasurableSet (C.misses ε δ) ∧
      ∀ x y, C.message x = C.message y := by
  let A := min ε ((1-ε)/2)
  obtain ⟨T,m,b,v⟩ := rectangle (lt_min u (by linarith : 0 < (1-ε)/2)) d
  let a (_ : Vec r) := (⟨0,z⟩ : Fin M)
  let G (_ : Fin M) : Vec r := 0
  let C := trick p h t δ a G T
  have c : Legal C := trick_legal p h t δ measurable_const G m
  have f (i y) : Cube (C.decode i y) := by
    change Cube (if y ∈ hit h δ T then (1:Vec r) else 0)
    split
    · exact fun _ => ⟨zero_le_one,le_rfl⟩
    exact fun _ => ⟨le_rfl,zero_le_one⟩
  have l := zero_le_one.trans t
  refine ⟨inside C c l,fun H => v ?_,fun _ _ => rfl⟩
  have J : MeasurableSet (actual C ε δ) := by
    rw [← inside_fails c l u.le d.le f]
    exact (MeasurableEmbedding.subtype_coe (box_measurable r)).measurableSet_image' H
  have g : ∀ z ∈ T, z.1 ∈ Icc 0 ((1-ε)/2) ∧ z.2 ∈ Icc 0 δ := by
    intro w q
    obtain ⟨⟨s,o⟩,j⟩ := b w q
    exact ⟨⟨s,o.trans (min_le_right _ _)⟩,j⟩
  have eq : Icc 0 A ∩ Failure.line p ⁻¹' actual C ε δ = Prod.fst '' T := by
    ext x
    by_cases D : x ∈ Icc 0 A
    · have le := D.2.trans (min_le_left _ _)
      have good (i) : Failure.line p x i ∈ Icc 0 ε := by
        unfold Failure.line
        split
        · exact ⟨D.1,le⟩
        exact ⟨le_rfl,u.le⟩
      have inside' : Cube (Failure.line p x) := fun i =>
        ⟨(good i).1,(good i).2.trans e.le⟩
      have J' : Within ε (Failure.line p x) (G (a (Failure.line p x))) := by
        intro i
        change Failure.line p x i ≤ 0+ε ∧ 0 ≤ Failure.line p x i+ε
        exact ⟨by simpa using (good i).2,add_nonneg (good i).1 u.le⟩
      rw [mem_inter_iff,mem_preimage,show Failure.line p x ∈ actual C ε δ ↔ _ from
        detect p h t e inside' J' g]
      simp [D,line_zero,Failure.line]
    · have n : x ∉ Prod.fst '' T := by
        rintro ⟨y,q,rfl⟩
        exact D (b _ q).1
      simp [D,n]
  rw [← eq]
  exact measurableSet_Icc.inter (line_meas p J)

theorem borel_fixed (r k : ℕ) (z : 0 < M) (t : 1 ≤ L) (u : 0 < ε) (e : ε < 1)
    (d : 0 ≤ δ) : (∀ C : Code r k M L, MeasurableSet (C.misses ε δ)) ↔
      r = 0 ∨ δ = 0 ∨ k ≤ 2 := by
  refine ⟨fun w => ?_,fun b => (borel_iff r k t u e d).mpr b M⟩
  by_contra! h
  obtain ⟨C,b,_⟩ := bad_fixed (Nat.pos_of_ne_zero h.1) h.2.2 t u e
    (lt_of_le_of_ne d (Ne.symm h.2.1)) z
  exact b (w C)

end
end Channel.Domain
