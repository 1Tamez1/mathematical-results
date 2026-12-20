import Presentation.SlotSeeds

/-! Finite shared randomness. Every source point is good against
every allowed perturbation, except on a specified fraction of seeds.
This bound allows the perturbation to depend on the seed. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def Public {M : ℕ} (ε δ p : ℝ) (F : Fin P → RealCode r k M L) :=
  ∀ x, Cube x →
    ((univ.filter (fun i => ¬(F i).Good ε δ x)).card:ℝ) ≤ p * P

lemma Budget.select_seeds (b : Budget n k B S σ L) (m : ℕ) (jp : j ≤ k)
    (d : 0 < δ) (q : 3*δ < σ) (a : 1 ≤ n*ε)
    (u : P * (k+m).choose j ≤ S^j) :
    ∃ F : Fin P → RealCode (k+m) k (alphabet n B (k-j+1) k m) L,
      ∀ x, Cube x → (univ.filter (fun i => ¬(F i).Good ε δ x)).card ≤ (k+m).choose j := by
  obtain ⟨V,l,v⟩ := small_family b.banks (jp.trans (Nat.le_add_right k m)) u
  let e : (↑V : Type) ≃ Fin P :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,l])
  let f (i : Fin P) := (e.symm i).val
  refine ⟨fun i => b.code (k-j+1) m δ (f i),fun x r => ?_⟩
  have t : Function.Injective f := fun _ _ c => e.symm.injective (Subtype.ext c)
  refine le_trans (card_le_card_of_injOn f ?_ t.injOn) (spread_count v n k x)
  intro i h
  refine mem_inter.mpr ⟨(e.symm i).property,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  by_contra! p
  exact (mem_filter.mp h).2 (b.success d q a r ((survivors p).resolve_right (not_lt.mpr jp)))

theorem Budget.shared (b : Budget n k B S σ L) (m : ℕ) (jp : j ≤ k)
    (d : 0 < δ) (q : 3*δ < σ) (a : 1 ≤ n*ε)
    (u : P * (k+m).choose j ≤ S^j) {p : ℝ} (g : ((k+m).choose j:ℝ) ≤ p*P) :
    ∃ F : Fin P → RealCode (k+m) k (alphabet n B (k-j+1) k m) L,
      Public ε δ p F := by
  obtain ⟨F,z⟩ := b.select_seeds m jp d q a u
  exact ⟨F,fun x c => (Nat.cast_le.mpr (z x c)).trans g⟩

lemma Public.all {M : ℕ} {p : ℝ} {F : Fin P → RealCode r k M L}
    (c : Public ε δ p F) (z : p*P < 1) (i : Fin P) (x) (v : Cube x) :
    (F i).Good ε δ x := by
  by_contra h
  have t := (c x v).trans_lt z
  have u := Finset.card_pos.mpr (show (univ.filter (fun i => ¬(F i).Good ε δ x)).Nonempty from
    ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  exact t.not_ge (by exact_mod_cast u)

end
end Presentation.Mesh
