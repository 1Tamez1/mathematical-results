import Channel.SimplexCode
import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting a finite tuple contracts maximum distance. A finite Borel
tag records any permutation giving the sorted tuple, including ties. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r : ℕ}

abbrev Perm (r : ℕ) := Equiv.Perm (Fin r)
def count (r : ℕ) := Fintype.card (Perm r)
def ord (x : Vec r) := x ∘ Tuple.sort x

lemma ord_mono (x : Vec r) : Monotone (ord x) := Tuple.monotone_sort x

lemma ord_le (x y : Vec r) (j : Fin r) : ord x j ≤ ord y j + dist x y := by
  let a := ord y j
  let σ := (Tuple.sort y).trans (Tuple.sort x).symm
  have h := (Tuple.lt_card_le_iff_apply_le_of_monotone _ a (ord_mono y) j).mpr le_rfl
  have v (i : Fin r) (hi : ord y i ≤ a) : ord x (σ i) ≤ a + dist x y := by
    have t := (within_dist dist_nonneg).mpr (le_refl (dist x y)) (Tuple.sort y i)
    simp only [ord,σ,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact t.1.trans (add_le_add hi le_rfl)
  let f : {i // ord y i ≤ a} → {i // ord x i ≤ a + dist x y} :=
    fun i => ⟨σ i,v i i.property⟩
  have b : Function.Injective f :=
    fun _ _ e => Subtype.ext (σ.injective (congrArg Subtype.val e))
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone _ _ (ord_mono x) j).mp
    (lt_of_lt_of_le h (Fintype.card_le_of_injective f b))

lemma ord_dist (x y : Vec r) : dist (ord x) (ord y) ≤ dist x y := by
  rw [← within_dist dist_nonneg]
  exact fun j => ⟨ord_le x y j,by rw [dist_comm]; exact ord_le y x j⟩

lemma ord_cont (r : ℕ) : Continuous (ord (r:=r)) :=
  (LipschitzWith.of_dist_le_mul (K:=1) (fun x y => by simpa using ord_dist x y)).continuous

lemma ord_in {x : Vec r} (v : Cube x) : Cube (ord x) := fun j => v (Tuple.sort x j)

def inverse (r : ℕ) (j : Fin (count r)) := ((Fintype.equivFin (Perm r)).symm j).symm

lemma ord_labels (r : ℕ) :
    ∃ a : Vec r → Fin (count r), Measurable a ∧ ∀ x i, ord x (inverse r (a x) i) = x i := by
  let D (σ : Perm r) := {x : Vec r | ord x = x ∘ σ}
  have c (σ : Perm r) : MeasurableSet (D σ) :=
    (isClosed_eq (ord_cont r) (show Continuous (fun x : Vec r => x ∘ σ)
      by apply continuous_pi; intro i; exact continuous_apply _)).measurableSet
  obtain ⟨a,b,t⟩ := label_exists D c
  refine ⟨a,b,fun x i => ?_⟩
  have u : ord x = x ∘ (Fintype.equivFin (Perm r)).symm (a x) :=
    t x ⟨Tuple.sort x,rfl⟩
  rw [u,inverse,Function.comp_apply,Equiv.apply_symm_apply]

end
end Channel.Simplex
