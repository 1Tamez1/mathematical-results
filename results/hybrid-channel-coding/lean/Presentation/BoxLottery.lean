import Presentation.BoxRows

/-! A finite family of maps selected by a random offset. Marks may be
conservative and cover every transition into the next degree. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {Z : Type*} {S : Cells Y} {T : Cells Z}
variable {P H : ℕ → Y → Finset Y} {Q K : ℕ → Z → Finset Z}
variable {M A : Y → Finset Y} {N B : Z → Finset Z}
variable {k l d e : ℕ}

variable {R : ℕ → ℕ}

variable {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}

structure Draw (S : Cells Y) (R : ℕ → ℕ) (k n : ℕ) (U : Type*) [Fintype U] where
  proj : U → ℕ → Y → Finset Y
  sweep : U → ℕ → Y → Finset Y
  mark : ℕ → Y → Finset U
  law : ∀ u, Motion S (proj u) (sweep u)
  count : ∀ u, Rows S (proj u) (sweep u) R k
  basic : ∀ {i u y z}, z ∈ proj u i y → u ∈ mark i z
  after : ∀ {i u y z}, z ∈ proj u (i+1) y → u ∈ mark i z
  lift : ∀ {i u y z}, z ∈ sweep u (i+1) y → u ∈ mark i z
  rare : ∀ i z, (mark i z).card * (R i)^(S.dim z) ≤ Fintype.card U
  cutoff : ∀ i z, n < R i → 0 < S.dim z → mark i z = ∅

def Draw.prod (p : Draw S R k n U) (q : Draw T R l n V) (m : Monotone R) :
    Draw (S.prod T) R (k+l) n (U × V) where
  proj u := stack (p.proj u.1) (q.proj u.2)
  sweep u := sweepPair (p.proj u.1) (p.sweep u.1) (q.proj u.2) (q.sweep u.2)
  mark i z := p.mark i z.1 ×ˢ q.mark i z.2
  law u := (p.law u.1).stack (q.law u.2) (p.count u.1).toSteps
  count u := (p.count u.1).pair (q.count u.2) m
  basic := by
    intro i u y z a
    obtain ⟨b,c⟩ := mem_product.mp a
    exact mem_product.mpr ⟨p.basic b,q.basic c⟩
  after := by
    intro i u y z a
    obtain ⟨b,c⟩ := mem_product.mp a
    exact mem_product.mpr ⟨p.after b,q.after c⟩
  lift := by
    intro i u y z a
    rcases mem_union.mp a with e|e
    · obtain ⟨b,c⟩ := mem_product.mp e
      exact mem_product.mpr ⟨p.lift b,q.basic c⟩
    obtain ⟨b,c⟩ := mem_product.mp e
    exact mem_product.mpr ⟨p.after b,q.lift c⟩
  rare i z := by
    rw [card_product,Fintype.card_prod]
    change _ * (R i)^(S.dim z.1+T.dim z.2) ≤ _
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul (p.rare _ _) (q.rare _ _)
  cutoff i z e t := by
    change 0 < S.dim z.1+T.dim z.2 at t
    by_cases h : 0 < S.dim z.1
    · simp [p.cutoff _ _ e h]
    simp [q.cutoff i z.2 e (by omega)]

def weight (S : Cells Y) (R : ℕ → ℕ) (n : ℕ) (z : Y) :=
  if n < R (S.dim z) ∧ 0 < S.dim z then (0 : ℝ)
  else ((R (S.dim z) : ℝ) ^ (S.dim z))⁻¹

lemma Draw.sparse (p : Draw S R k n U) (j : ∀ i, 0 < R i) :
    Rare S p.proj p.sweep (weight S R n) := by
  intro z
  have t : tickets S p.proj p.sweep z ⊆ p.mark (S.dim z) z := by
    intro u v
    rcases (mem_filter.mp v).2 with ⟨y,e⟩|⟨y,e⟩
    · exact p.basic e
    exact p.lift e
  have f : ((tickets S p.proj p.sweep z).card : ℝ) ≤
      (p.mark (S.dim z) z).card := by exact_mod_cast card_le_card t
  apply f.trans
  rw [weight]
  split
  · next a => simp [p.cutoff _ _ a.1 a.2]
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact pow_pos (by exact_mod_cast j _) _)]
  exact_mod_cast p.rare _ _

end
end Presentation.Mesh
