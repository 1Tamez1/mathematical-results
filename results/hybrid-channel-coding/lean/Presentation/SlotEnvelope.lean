import Presentation.SlotSymbols

/-! A bounded Lipschitz selection of real intervals. Pairwise
compatibility in opposite directions is sufficient. The proof uses a
supremum of cones, including zero as a lower obstacle. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

lemma Within.flip {x y : Vector r} (h : Within t x y) : Within t y x :=
  fun i => (h i).symm

structure Band (L : ℝ) (f g : Vector r → ℝ) : Prop where
  velocity : 0 ≤ L
  below : ∀ x, Cube x → f x ≤ 1
  above : ∀ x, Cube x → 0 ≤ g x
  compatible : ∀ {x y t}, Cube x → Cube y → 0 ≤ t → Within t x y → f x ≤ g y + L*t

def cones (L : ℝ) (f : Vector r → ℝ) (x : Vector r) : Set ℝ :=
  {z | z = 0 ∨ ∃ y t, Cube y ∧ 0 ≤ t ∧ Within t x y ∧ z = f y - L*t}

def envelope (L : ℝ) (f : Vector r → ℝ) (x : Vector r) := sSup (cones L f x)

variable {f g : Vector r → ℝ} (b : Band L f g) {x y : Vector r}

include b

lemma Band.limit (x : Vector r) : ∀ z ∈ cones L f x, z ≤ 1 := by
  rintro z (rfl|⟨y,t,v,w,_,rfl⟩)
  · exact zero_le_one
  exact (sub_le_self _ (mul_nonneg b.velocity w)).trans (b.below _ v)

lemma Band.range (x : Vector r) : 0 ≤ envelope L f x ∧ envelope L f x ≤ 1 :=
  ⟨le_csSup ⟨1,b.limit x⟩ (show (0:ℝ) ∈ cones L f x from Or.inl rfl),
    csSup_le ⟨0,Or.inl rfl⟩ (b.limit x)⟩

lemma Band.select (h : Cube x) : f x ≤ envelope L f x ∧ envelope L f x ≤ g x := by
  constructor
  · exact le_csSup ⟨1,b.limit x⟩ (show f x ∈ cones L f x from
      Or.inr ⟨x,0,h,le_rfl,Within.self _ le_rfl,by ring⟩)
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro z (rfl|⟨y,t,v,w,e,rfl⟩)
  · exact b.above _ h
  exact sub_le_iff_le_add.mpr (b.compatible v h w e.flip)

lemma Band.lip (a : 0 ≤ t) (u : Within t x y) :
    envelope L f x ≤ envelope L f y + L*t := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro z (rfl|⟨w,d,h,g',v,rfl⟩)
  · exact add_nonneg (b.range y).1 (mul_nonneg b.velocity a)
  have e : f w - L*(t+d) ∈ cones L f y :=
    Or.inr ⟨w,t+d,h,add_nonneg a g',u.flip.triangle v.flip,rfl⟩
  have p := le_csSup (show BddAbove (cones L f y) from ⟨1,b.limit y⟩) e
  unfold envelope
  linarith

end
end Presentation.Mesh
