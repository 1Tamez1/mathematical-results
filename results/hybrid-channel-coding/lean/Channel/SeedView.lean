import Channel.Compatible
import Channel.Receiver

/-! A receiver sees a Borel function v of the seed. Use v = id for
public randomness and the constant map to Unit for encoder-only randomness. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {ρ : Measure Y} {r k M : ℕ} {L ε δ p : ℝ} {v : Y → Z}

def Viewed (ρ : Measure Y) (v : Y → Z) (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (F : Y → Code r k M L) (g : (Z × Fin M) × Vec k → X r),
    Coupled F ∧ Pointwise F ρ ε δ p ∧ Measurable g ∧
    ∀ y b w, (F y).decoder (b,w) = g ((v y,b),w)

def SeedPairs (ρ : Measure Y) (v : Y → Z) (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (f : Y × X r → X k) (t : Y × X r → Fin M) (V : Set (Y × X r)),
    Measurable f ∧ Measurable t ∧ MeasurableSet V ∧
    (∀ y x x', dist (f (y,x)) (f (y,x')) ≤ L*dist x x') ∧
    (∀ x, ρ.real {y | (y,x) ∉ V} ≤ p) ∧
    Compatible V (fun a => (v a.1,t a)) (fun a => (f a).val) Prod.snd ε δ

theorem full_view :
    Viewed ρ id r k L ε δ p M ↔ PublicBudget ρ r k L ε δ p M := by
  refine ⟨fun ⟨F,_,c,h,_⟩ => ⟨F,c,h⟩,?_⟩
  rintro ⟨F,c,h⟩
  exact ⟨F,fun a => (F a.1.1).decoder (a.1.2,a.2),c,h,c.decode.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)),fun _ _ _ => rfl⟩

theorem hidden_view [IsProbabilityMeasure ρ] :
    Viewed ρ (fun _ => ()) r k L ε δ p M ↔ PrivateWith ρ r k L ε δ p M := by
  constructor
  · rintro ⟨F,g,c,h,_,w⟩
    refine ⟨F,c,?_,h⟩
    intro y z
    funext a
    exact (w y a.1 a.2).trans (w z a.1 a.2).symm
  rintro ⟨F,c,t,h⟩
  have T : ∀ᵐ _ ∂ρ, True := Filter.Eventually.of_forall fun _ => trivial
  obtain ⟨s,_⟩ := T.exists
  exact ⟨F,fun a => (F s).decoder (a.1.2,a.2),c,h,(F s).table.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd),
    fun y b w => congrFun (t y s) (b,w)⟩

variable [StandardBorelSpace Y] [StandardBorelSpace Z] [IsFiniteMeasure ρ]

theorem viewed_iff (b : Measurable v) (l : 0 ≤ L) (e : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Viewed ρ v r k L ε δ p M ↔ SeedPairs ρ v r k L ε δ p M := by
  haveI : StandardBorelSpace (X r) := (box_measurable r).standardBorel
  constructor
  · rintro ⟨F,g,c,h,_,w⟩
    obtain ⟨E,m,u,a⟩ := (c.product l e d q).mp h
    let V : Set (Y × X r) := Prod.swap ⁻¹' Eᶜ
    refine ⟨fun t => (F t.1).signal t.2,fun t => (F t.1).message t.2,V,c.signal,c.tag,
      measurable_swap m.compl,fun y => (F y).speed,?_,?_⟩
    · intro x
      simpa only [V,Set.mem_preimage,Prod.swap_prod_mk,Set.mem_compl_iff,not_not] using u x
    apply Reads.compatible (g:=g) d
    rintro ⟨y,x⟩ hx z hz
    have t := a x (Set.mem_univ _) y hx z hz
    rw [w] at t
    exact t
  rintro ⟨f,t,V,cf,ct,m,u,a,h⟩
  obtain ⟨g,cg,o⟩ := (decoder_iff m ((b.comp measurable_fst).prodMk ct)
    measurable_snd (measurable_subtype_coe.comp cf) e d).mp h
  have j : Measurable (fun z : Y × Fin M × Vec k => g ((v z.1,z.2.1),z.2.2)) :=
    cg.comp (((b.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  let C (y : Y) : Code r k M L :=
    ⟨fun x => f (y,x), u y, fun x => t (y,x),fun z => g ((v y,z.1),z.2),
      ct.comp (measurable_prodMk_left (x:=y)),j.comp (measurable_prodMk_left (x:=y))⟩
  refine ⟨C,g,⟨cf,ct,j⟩,fun x => ?_,cg,fun _ _ _ => rfl⟩
  refine (measureReal_mono ?_).trans (a x)
  exact fun y z w => z (o (y,x) w)

end
end Channel.Domain
