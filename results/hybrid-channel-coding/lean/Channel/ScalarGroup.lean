import Channel.ScalarFence
import Channel.ScalarSplit

/-! In four dimensions a weak cut needs at least five tags.
Four groups of sizes five, one, five, five suffice. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

open Harper

theorem weak_four {M : ℕ} (p : Plan false 4 1 M) : 5 ≤ M := by
  obtain ⟨F,_,d⟩ := p
  have g := d.tests
  by_contra! h
  obtain ⟨w,a,b⟩ := small_jump (F ∘ key) M 6 (by decide) g.tied
  obtain ⟨D,u,e⟩ := g.fence w
  exact h.not_ge ((e.four a (b.trans (by omega))).trans u)

abbrev Four := Node 4 1

def pivot : Four := ![1,1,0,0]

def group (x : Four) : ℕ :=
  if degree x ≤ 1 then 0 else if x = pivot then 1 else if degree x = 2 then 2 else 3

def middleSet : Finset Four := insert pivot (univ.filter fun x => degree x = 1)

lemma pivot_deg : degree pivot = 2 := by decide

lemma five (w : Four) : (univ.filter fun x => group x = group w).card ≤ 5 := by
  have f : ∀ i : Fin 4, (univ.filter fun x => group x = i.val).card ≤ 5 := by decide
  have d : group w < 4 := by unfold group; split_ifs <;> decide
  exact f ⟨_,d⟩

lemma middle_five : middleSet.card ≤ 5 := by decide

lemma pad (S : Finset Four) (h : S.card ≤ 5) :
    ∃ D : Fin 5 → Four, ∀ x ∈ S, ∃ i, D i = x := by
  let g : S → Fin 5 := Fin.castLE (by simpa using h) ∘ Fintype.equivFin _
  have j : Function.Injective g := (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let D (i : Fin 5) := if u : ∃ T : S, g T = i then u.choose.val else pivot
  refine ⟨D,fun x u => ?_⟩
  let T : S := ⟨x,u⟩
  have v : ∃ A : S, g A = g T := ⟨T,rfl⟩
  exact ⟨g T,by rw [show D _ = _ from dif_pos v,(j v.choose_spec)]⟩

end
end Channel.ScalarPlan
