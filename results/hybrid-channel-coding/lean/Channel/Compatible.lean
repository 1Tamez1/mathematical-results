import Channel.BorelCenter
import Channel.LiteralFailure

/-! An exact reconstruction criterion on a Borel set. The observation
may consist of a message, seed, side information, or any of these. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z]
    [StandardBorelSpace A] [StandardBorelSpace Z] {V : Set A} {obs : A → Z}
    {r k M : ℕ} {u : A → X r} {ε δ L : ℝ} {f : A → Vec k}

def Compatible {A Z : Type} (V : Set A) (obs : A → Z) (f : A → Vec k)
    (u : A → X r) (ε δ : ℝ) :=
  ∀ x ∈ V, ∀ y ∈ V, obs x = obs y → dist (f x) (f y) ≤ 2*δ → dist (u x) (u y) ≤ 2*ε

def Reads {A Z : Type} (V : Set A) (obs : A → Z) (f : A → Vec k) (u : A → X r)
    (g : Z × Vec k → X r) (ε δ : ℝ) :=
  ∀ x ∈ V, ∀ w : Vec k, ‖w‖ ≤ δ → ‖(g (obs x,f x+w)).val-(u x).val‖ ≤ ε

omit [MeasurableSpace A] [MeasurableSpace Z] [StandardBorelSpace A] [StandardBorelSpace Z] in
lemma Reads.near {g : Z × Vec k → X r} (h : Reads V obs f u g ε δ) {x : A} (v : x ∈ V)
    {z : Vec k} (b : dist (f x) z ≤ δ) : dist (u x) (g (obs x,z)) ≤ ε := by
  rw [dist_comm,dist_eq_norm] at b
  have t := h x v (z-f x) b
  rw [add_sub_cancel,← dist_eq_norm,dist_comm] at t
  exact t

omit [MeasurableSpace A] [MeasurableSpace Z] [StandardBorelSpace A] [StandardBorelSpace Z] in
lemma Reads.compatible {g : Z × Vec k → X r} (d : 0 ≤ δ) (h : Reads V obs f u g ε δ) :
    Compatible V obs f u ε δ := by
  intro x hx y hy a b
  rw [two_mul] at b ⊢
  obtain ⟨z,c,w⟩ := Sample.common ((within_dist (add_nonneg d d)).mpr b)
  have t := h.near hx ((within_dist d).mp c)
  rw [a] at t
  exact (dist_triangle_right _ _ _).trans (add_le_add t (h.near hy ((within_dist d).mp w)))

theorem decoder_iff (a : MeasurableSet V) (m : Measurable obs) (b : Measurable u)
    (v : Measurable f) (e : 0 ≤ ε) (d : 0 ≤ δ) :
    Compatible V obs f u ε δ ↔ ∃ g, Measurable g ∧ Reads V obs f u g ε δ := by
  refine ⟨fun c => ?_,fun ⟨_,_,h⟩ => h.compatible d⟩
  let S := {t : A × Vec k | t.1 ∈ V ∧ dist (f t.1) t.2 ≤ δ}
  have j : MeasurableSet S := (measurable_fst a).inter
    (measurableSet_le ((v.comp measurable_fst).dist measurable_snd) measurable_const)
  let o (t : A × Vec k) := (obs t.1,t.2)
  have n : Measurable o := (m.comp measurable_fst).prodMk measurable_snd
  have l (x) (hx : x ∈ S) (y) (hy : y ∈ S) (q : o x = o y) :
      dist (u x.1) (u y.1) ≤ 2*ε := by
    obtain ⟨i,k⟩ := Prod.mk.inj q
    apply c _ hx.1 _ hy.1 i
    rw [two_mul]
    exact (dist_triangle_right _ _ y.2).trans (add_le_add (k ▸ hx.2) hy.2)
  obtain ⟨g,w,h⟩ := center j n (b.comp measurable_fst) e l
  refine ⟨g,w,fun x hx z hz => ?_⟩
  have r : (x,f x+z) ∈ S := ⟨hx,by simpa only [dist_self_add_right] using hz⟩
  rw [← dist_eq_norm,dist_comm]
  exact h _ r

theorem legalize_decoder (a : MeasurableSet V) (m : Measurable obs) (b : Measurable u)
    (v : Measurable f) (e : 0 ≤ ε) (d : 0 ≤ δ) :
    (∃ g, Reads V obs f u g ε δ) ↔ ∃ g, Measurable g ∧ Reads V obs f u g ε δ := by
  rw [← decoder_iff a m b v e d]
  exact ⟨fun ⟨_,h⟩ => h.compatible d,fun h => by
    obtain ⟨g,_,w⟩ := (decoder_iff a m b v e d).mp h
    exact ⟨g,w⟩⟩

theorem budget_pairs {ν : Measure (X r)} {p : ℝ} (l : 0 ≤ L) (e : 0 ≤ ε) (d : 0 ≤ δ) :
    Budget ν k L ε δ p M ↔
      ∃ (f : X r → X k) (b : X r → Fin M) (G : Set (X r)),
        (∀ x y, dist (f x) (f y) ≤ L*dist x y) ∧ Measurable b ∧
        MeasurableSet G ∧ 1-p ≤ ν.real G ∧ Compatible G b (fun x => (f x).val) id ε δ := by
  haveI : StandardBorelSpace (X r) := (box_measurable r).standardBorel
  constructor
  · rintro ⟨C,G,c,t,h⟩
    exact ⟨C.signal,C.message,G,C.speed,C.tag,c,t,
      (decoder_iff c C.tag measurable_id (C.report l) e d).mpr ⟨C.decoder,C.table,h⟩⟩
  rintro ⟨f,b,G,s,m,c,t,w⟩
  have q : LipschitzWith ⟨L,l⟩ f := LipschitzWith.of_dist_le_mul s
  obtain ⟨g,n,h⟩ := (decoder_iff c m measurable_id
    (measurable_subtype_coe.comp q.continuous.measurable) e d).mp w
  exact ⟨⟨f,s,b,g,m,n⟩,G,c,t,h⟩

end
end Channel.Domain
