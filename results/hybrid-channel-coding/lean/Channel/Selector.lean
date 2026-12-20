import Channel.Certified

/-! A tag need only guarantee sufficiently many common survivors.
A fixed subset can be announced, or a redundant code can dispense
with the tag entirely. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {k j s M : ℕ}

structure Selector (k j s M : ℕ) where
  tag : Finset (Fin k) → Fin M
  enough : ∀ a b, a.card < j → b.card < j → tag a = tag b → s ≤ (aᶜ ∩ bᶜ).card

def alone (w : 2*(j-1)+s ≤ k) : Selector k j s 1 where
  tag _ := 0
  enough a b u v _ := by
    rw [← compl_union,card_compl,Fintype.card_fin]
    have g := card_union_le a b
    omega

abbrev Options (k s : ℕ) := ↥(powersetCard s (univ : Finset (Fin k)))

lemma option_count (k s : ℕ) : Fintype.card (Options k s) = k.choose s := by
  unfold Options
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

lemma nominate (u : 0 < j) (v : j ≤ k) :
    Nonempty (Selector k j (k-j+1) (k.choose (k-j+1))) := by
  let s := k-j+1
  let f := Fintype.equivFinOfCardEq (α:=Options k s) (option_count k s)
  have pick (a : Finset (Fin k)) : ∃ T : Options k s, a.card < j → T.val ⊆ aᶜ := by
    by_cases w : a.card < j
    · have h : s ≤ aᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨p,hp,b⟩ := exists_subset_card_eq h
      exact ⟨⟨p,mem_powersetCard.mpr ⟨subset_univ _,b⟩⟩,fun _ => hp⟩
    have t : s ≤ (univ : Finset (Fin k)).card := by rw [card_univ,Fintype.card_fin]; omega
    obtain ⟨p,hp,b⟩ := exists_subset_card_eq t
    exact ⟨⟨p,mem_powersetCard.mpr ⟨hp,b⟩⟩,fun e => False.elim (w e)⟩
  choose T hT using pick
  refine ⟨⟨fun a => f (T a),?_⟩⟩
  intro a b q p e
  have t := f.injective e
  have g : (T a).val ⊆ bᶜ := t.symm ▸ hT b p
  have w := card_le_card (subset_inter (hT a q) g)
  rwa [(mem_powersetCard.mp (T a).property).2] at w

end
end Channel.Minimal
