import Channel.Pointwise
import Channel.QueryLottery
import Channel.ScalarPrescribed

/-! The product certificate applies also to the scalar and side
information models. In finite families, the actual and certified
operational budgets coincide at exactly the same integers. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {ρ : Measure Y} [IsFiniteMeasure ρ]
    {p ε δ L : ℝ} {k r M P : ℕ}

lemma ProductCertificate.finite {S : Set X} {g : Fin P → X → Prop}
    (a : 0 < P) (h : ProductCertificate S g (coins P) p) :
    ∃ E : Fin P → Set X, (∀ i, MeasurableSet (E i)) ∧
      (∀ i x, x ∈ S → x ∉ E i → g i x) ∧ ∀ x, hits E x ≤ p*P := by
  obtain ⟨B,m,u,v⟩ := h
  let E (i : Fin P) := {x | (x,i) ∈ B}
  refine ⟨E,fun _ => measurable_prodMk_right m,fun i x q => v x q i,fun x => ?_⟩
  have t := u x
  rw [coins_real,div_le_iff₀ (by exact_mod_cast a : (0:ℝ) < P)] at t
  have b : (univ.filter (fun i => x ∈ E i)) =
      univ.filter (fun i => i ∈ {y | (x,y) ∈ B}) := by ext; simp [E]
  rw [hits,b]
  exact t

theorem Seed.certificate (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Seed.Budget ρ r k L ε δ p M ↔
      ∃ F : Y → RealCode r k M L, Joint F ∧
        ProductCertificate (unitBox r) (fun y x => (F y).Good ε δ x) ρ p :=
  exists_congr fun _ => and_congr_right fun b => b.product u d q

theorem Seed.shared_iff (a : 0 < P) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Seed.Budget (coins P) r k L ε δ p M ↔ Shared r k L ε δ p M P := by
  haveI := coins_prob a
  refine ⟨fun h => ?_,fun h => Seed.of_shared h l⟩
  obtain ⟨F,b,h⟩ := (Seed.certificate u d q).mp h
  obtain ⟨E,c,w,v⟩ := h.finite a
  exact ⟨a,F,E,b.legal,c,w,fun x _ => v x⟩

theorem Actual.select_product [IsProbabilityMeasure ρ] {F : Y → RealCode r k M L}
    (b : Joint F) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p)
    (h : Actual F ρ ε δ p) : Worst r k L ε δ p M := by
  intro μ prior
  haveI := prior.1
  obtain ⟨y,E,m,v,g⟩ := ProductCertificate.select (ν:=μ) ((b.product u d q).mp h)
  exact ⟨F y,b.legal _,E,m,v,g⟩

namespace Modulus

variable {ω : ℝ → ℝ}

theorem Joint.product {F : Y → Code r M ω} (b : Joint F)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Actual F ρ ε δ p ↔
      ProductCertificate (unitBox r) (fun y x => (F y).Good ε δ x) ρ p :=
  (b.observation u d).product q

theorem Seeded.fixed_iff (s : Shape ω) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Seeded.Fixed r ω ε δ p P M ↔ Family r ω ε δ p M P := by
  refine ⟨?_,Seeded.certified⟩
  rintro ⟨a,F,w⟩
  haveI := coins_prob a
  obtain ⟨E,c,h,t⟩ := (((Joint.finite s F).product u d q).mp w).finite a
  exact ⟨a,F,E,c,h,fun x _ => t x⟩

end Modulus

namespace Query

theorem Joint.product {d b m : ℕ} {T : Problem d b m} {F : Y → Code T k M L}
    (a : Joint F) (v : ContinuousOn T.value T.domain) (u : 0 ≤ δ) (q : 0 ≤ p) :
    Actual F ρ ε δ p ↔
      ProductCertificate T.domain (fun y x => (F y).Good ε δ x) ρ p :=
  (a.observation v u ε).some.product q

end Query

end
end Channel
