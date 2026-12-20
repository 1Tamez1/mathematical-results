import Channel.FixedLaw

/-! On exact readings no label is needed. Under positive noise, half-open
bins of width twice the noise need just one parity bit per axis. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

def shades (k : ℕ) (δ : ℝ) := if δ = 0 then 1 else 2^k

def paint (q : Fin k → ℤ) := fun i => (⟨(q i % 2).toNat,by omega⟩ : Fin 2)

def mid (δ : ℝ) (q : Fin k → ℤ) : Vec k := fun i => q i*(2*δ)+δ

lemma paint_unique {a b : Fin k → ℤ} (h : nearby a b) (t : paint a = paint b) : a = b := by
  funext i
  have v := congrArg (fun c => (c i).val) t
  change (a i % 2).toNat = (b i % 2).toNat at v
  obtain ⟨x,y⟩ := h i
  omega

lemma bin_tables (k : ℕ) (d : 0 ≤ δ) :
    ∃ (c : Vec k → Vec k) (t : Vec k → Fin (shades k δ)),
      Measurable c ∧ Measurable t ∧ (∀ y, dist y (c y) ≤ δ) ∧
        ∀ x y, t x = t y → dist x y ≤ 2*δ → c x = c y := by
  rcases d.eq_or_lt with h|h
  · subst δ
    rw [shades,if_pos rfl]
    exact ⟨id,fun _ => 0,measurable_id,measurable_const,fun y => (dist_self y).le,
      fun x y _ b => dist_le_zero.mp (by simpa using b)⟩
  rw [shades,if_neg h.ne']
  let a : (Fin k → Fin 2) ≃ Fin (2^k) := Fintype.equivFinOfCardEq (by simp)
  have p : 0 < 2*δ := by positivity
  have mc : Measurable (mid (k:=k) δ) := Measurable.of_discrete
  have mt : Measurable (a ∘ paint) := Measurable.of_discrete
  refine ⟨_,_,mc.comp (read_borel (2*δ)),mt.comp (read_borel (2*δ)),?_,?_⟩
  · intro y
    apply (within_dist d).mp
    intro i
    obtain ⟨w,z⟩ := reading_range p y i
    simp only [Function.comp_apply,mid]
    constructor <;> linarith
  intro x y g w
  exact congrArg (mid δ) (paint_unique (reading_near p ((within_dist p.le).mpr w))
    (a.injective g))

end
end Channel.Fixed
