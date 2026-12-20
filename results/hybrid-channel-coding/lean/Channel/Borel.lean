import Channel.Problem
import Presentation.SlotUniform
import Mathlib.MeasureTheory.Function.Floor

/-! No regularity is asked of the choice of a representative from a nonempty
candidate set. The arguments of that choice belong to a countable table. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma from_signature [Countable β] [MeasurableSingletonClass β] {g : α → β} {f : α → γ}
    (hg : Measurable g) (hf : ∀ x y, g x = g y → f x = f y) :
    Measurable f := by
  intro U _
  have e : f ⁻¹' U = g ⁻¹' (g '' (f ⁻¹' U)) := by
    ext x
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    rintro ⟨y,h,t⟩
    change f x ∈ U
    exact (hf y x t) ▸ (show f y ∈ U from h)
  rw [e]
  exact hg (Set.to_countable _).measurableSet

variable {n k m r B S T j M : ℕ} {σ L δ : ℝ}

lemma read_borel (δ : ℝ) : Measurable (reading (k:=k) δ) :=
  measurable_pi_lambda _ fun i =>
    ((show Measurable (fun x : Vec k => x i) from measurable_pi_apply i).div_const δ).floor

lemma table_borel (δ : ℝ) (A : Fin M → (Fin k → ℤ) → Vec r) :
    Measurable (fun z : Fin M × Vec k => A z.1 (reading δ z.2)) :=
  (show Measurable (Function.uncurry A) from Measurable.of_discrete).comp
    (measurable_fst.prodMk ((read_borel δ).comp measurable_snd))

lemma coarse_borel (n : ℕ) : Measurable (coarse (r:=r) n) :=
  measurable_pi_lambda _ fun i =>
    ((show Measurable (fun x : Vec r => x i) from measurable_pi_apply i).const_mul (n:ℝ)).nat_floor

def ticks (n T : ℕ) (x : Vec r) : Fin r → ℕ := fun i => tick n T (x i)

lemma ticks_borel (n T : ℕ) : Measurable (ticks (r:=r) n T) := by
  apply measurable_pi_lambda
  intro i
  have v : Measurable (fun x : Vec r => (n:ℝ) * x i) :=
    (measurable_pi_apply i).const_mul _
  exact ((v.sub ((show Measurable (Nat.cast : ℕ → ℝ) from Measurable.of_discrete).comp v.nat_floor)).const_mul (T:ℝ)).nat_floor

lemma busy_borel (n k j : ℕ) (h : Bank S r) :
    MeasurableSet {x : Vec r | j ≤ (busy n k h x).card} := by
  let W : Set (Fin r → ℕ) :=
    {u | j ≤ (univ.filter (fun i => (h i).val = u i / k)).card}
  exact (ticks_borel n (k*S)) (Set.to_countable W).measurableSet

lemma message_borel (n B s k m : ℕ) (h : Bank S (k+m)) :
    Measurable (message n B s k m h) := by
  refine from_signature ((coarse_borel n).prodMk (ticks_borel n (k*S))) ?_
  intro x y he
  have hc : coarse n x = coarse n y := congrArg Prod.fst he
  have ht : ticks n (k*S) x = ticks n (k*S) y := congrArg Prod.snd he
  have ht' (i) : tick n (k*S) (x i) = tick n (k*S) (y i) := congrFun ht i
  have hc' (l : Fin k) : change n h l x = change n h l y := by
    funext i
    simp only [change,extra,ht']
  simp only [message,packet,erased,hc,ht',hc']

lemma legal_budget (b : Budget n k B S σ L) (s m : ℕ) (δ : ℝ) (h : Bank S (k+m)) :
    Legal (b.code s m δ h) :=
  ⟨message_borel _ _ _ _ _ _,table_borel δ (lookup n B s k m σ L δ h)⟩

lemma legal_flat (n k m : ℕ) (δ : ℝ) (u : 1 ≤ L) :
    Legal (flatCode n k m δ u) := by
  constructor
  · refine from_signature (coarse_borel n) ?_
    intro x y e
    simp only [flatCode,simpleTag,e]
  exact table_borel δ (fun p => uniformTable n k m δ
    ((Fintype.equivFinOfCardEq (tag_number n k m δ)).symm p))

end
end Channel
