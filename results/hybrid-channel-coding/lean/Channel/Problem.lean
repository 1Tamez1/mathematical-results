import Presentation.SlotLength
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The statistical problem on the closed unit cube, using the ambient
Borel sigma algebra. The failure set is a certificate, so no projection
of an arbitrary Borel set has to be declared Borel. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

abbrev Vec (r : ℕ) := Fin r → ℝ
variable {r k M P : ℕ} {L ε δ p : ℝ} {μ : Measure (Vec r)}

def unitBox (r : ℕ) : Set (Vec r) := {x | Cube x}

lemma box_measurable (r : ℕ) : MeasurableSet (unitBox r) := by
  have e : unitBox r = Set.Icc (0 : Vec r) 1 := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [e]
  exact measurableSet_Icc

lemma within_dist {x y : Vec r} {a : ℝ} (ha : 0 ≤ a) :
    Within a x y ↔ dist x y ≤ a := by
  rw [dist_pi_le_iff ha]
  simp only [Within, Real.dist_eq, abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

lemma analog_lipschitz (C : RealCode r k M L) (hL : 0 ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ C.analog (unitBox r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact (within_dist (mul_nonneg hL dist_nonneg)).mp
    (C.lip hx hy dist_nonneg ((within_dist dist_nonneg).mpr le_rfl))

lemma good_iff_add (C : RealCode r k M L) (x : Vec r) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    C.Good ε δ x ↔ ∀ w : Vec k, ‖w‖ ≤ δ →
      ‖C.decode (C.digital x) (C.analog x + w) - x‖ ≤ ε := by
  constructor
  · intro h w hw
    rw [← dist_eq_norm,dist_comm]
    apply (within_dist he).mp
    apply h
    rw [within_dist hd,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hw
  intro h y hy
  rw [within_dist he,dist_comm,dist_eq_norm]
  have hw : ‖y - C.analog x‖ ≤ δ := by
    rw [← dist_eq_norm,dist_comm]
    exact (within_dist hd).mp hy
  simpa using h _ hw

/-- Borel maps. Only the restriction of the message to the cube matters.
The decoder is jointly measurable, with arbitrary real readings allowed. -/
structure Legal (C : RealCode r k M L) : Prop where
  digital : Measurable C.digital
  decode : Measurable (Function.uncurry C.decode)

def Prior (μ : Measure (Vec r)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, Cube x

def Pass (C : RealCode r k M L) (μ : Measure (Vec r)) (ε δ p : ℝ) : Prop :=
  Legal C ∧ ∃ E : Set (Vec r), MeasurableSet E ∧ μ.real E ≤ p ∧
    ∀ x, Cube x → x ∉ E → C.Good ε δ x

/-- This predicate has the worst-prior quantifier *before* selection of a code. -/
def Worst (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) : Prop :=
  ∀ μ : Measure (Vec r), Prior μ → ∃ C : RealCode r k M L, Pass C μ ε δ p

def AllPoints (r k : ℕ) (L ε δ : ℝ) (M : ℕ) : Prop :=
  ∃ C : RealCode r k M L, Legal C ∧ Entire C ε δ

/-- Pointwise finite public randomness, with a measurable failure certificate
for each seed, outside which the same seed handles the full closed noise ball. -/
def Shared (r k : ℕ) (L ε δ p : ℝ) (M P : ℕ) : Prop :=
  0 < P ∧ ∃ (F : Fin P → RealCode r k M L) (E : Fin P → Set (Vec r)),
    (∀ i, Legal (F i)) ∧ (∀ i, MeasurableSet (E i)) ∧
    (∀ i x, Cube x → x ∉ E i → (F i).Good ε δ x) ∧
    ∀ x, Cube x → ((univ.filter (fun i => x ∈ E i)).card:ℝ) ≤ p * P

lemma Pass.goodSet {C : RealCode r k M L} (h : Pass C μ ε δ p) (law : Prior μ) :
    ∃ G : Set (Vec r), MeasurableSet G ∧ 1-p ≤ μ.real G ∧
      ∀ x ∈ G, Cube x ∧ C.Good ε δ x := by
  obtain ⟨_,E,hE,b,g⟩ := h
  haveI := law.1
  refine ⟨unitBox r ∩ Eᶜ, (box_measurable _).inter hE.compl,?_,
    fun x hx => ⟨hx.1,g x hx.1 hx.2⟩⟩
  have eq : (unitBox r ∩ Eᶜ : Set (Vec r)) =ᵐ[μ] Eᶜ := by
    filter_upwards [law.2] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩
  rw [measureReal_congr eq, measureReal_compl hE, measureReal_univ_eq_one]
  exact sub_le_sub_left b _

lemma AllPoints.shared (a : AllPoints r k L ε δ M) (hp : 0 ≤ p) :
    Shared r k L ε δ p M 1 := by
  obtain ⟨C,c,g⟩ := a
  exact ⟨by decide,fun _ => C,fun _ => ∅,fun _ => c,fun _ => MeasurableSet.empty,
    fun _ x v _ => g x v,fun _ _ => by simpa using hp⟩

lemma AllPoints.worst (a : AllPoints r k L ε δ M) (hp : 0 ≤ p) :
    Worst r k L ε δ p M := by
  obtain ⟨C,c,g⟩ := a
  exact fun _ _ => ⟨C,c,∅,MeasurableSet.empty,by simpa using hp,fun x v _ => g x v⟩

lemma Shared.public (a : Shared r k L ε δ p M P) :
    ∃ F : Fin P → RealCode r k M L, (∀ i, Legal (F i)) ∧ Public ε δ p F := by
  obtain ⟨_,F,E,v,_,g,f⟩ := a
  refine ⟨F,v,fun x hx => le_trans ?_ (f x hx)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra z
  exact (mem_filter.mp hi).2 (g i x hx z)

lemma Shared.all_of_small (a : Shared r k L ε δ p M P) (h : p * P < 1) :
    AllPoints r k L ε δ M := by
  obtain ⟨F,u,f⟩ := a.public
  let i : Fin P := ⟨0,a.1⟩
  exact ⟨F i,u i,f.all h i⟩

/-- A common constant in both inequalities. Existence and lower bounds do
not depend on defining a minimum for an empty set. -/
def Order (A : ℕ → Prop) (T D : ℝ) : Prop :=
  (∀ M, A M → T ≤ D * M) ∧ ∃ M, A M ∧ (M:ℝ) ≤ D * T

end
end Channel
