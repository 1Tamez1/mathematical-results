import Proof.HadamardOrder
import Proof.Pack

/-! Theorem B, finite form and auxiliary mass estimate. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {n k D : ℕ} {p : Prop}

def Valid (L : List ℕ) (k : ℕ) :=
  ∀ d ∈ L, HadamardOrder (4*d) ∧ 0 < d ∧ d ≤ 2^k

lemma Valid.toOrder {L : List ℕ} (h : Valid L k) :
    ∀ d ∈ L, Presentation.DetRange.Order (4*d) ∧ 0 < d ∧ d ≤ 2^k := by
  intro d hd
  obtain ⟨o,m,b⟩ := h d hd
  exact ⟨normalized (by omega) o,m,b⟩

lemma Constructed.realized (h : Constructed n D k p) : Realized n D := by
  obtain ⟨X,f,i,size,A,a,z,w,_⟩ := h
  exact ⟨X,f,i,size,A,a,z,w,replace_binary w,replace_value w⟩

lemma Constructed.indices (h : Constructed n D k p) :
    ∃ (U : Square n) (s j : Fin n), Witness U s j D ∧ U s = pick s ∧ j ≠ s ∧
      (p → mass ((U⁻¹).col s) ≤ 7*(D:ℤ)+2^(k+1)) := by
  obtain ⟨X,f,i,size,A,a,z,w,src,ne,bound⟩ := h
  let e := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card (Fin n) by simp [size])
  refine ⟨_,_,_,witness_reindex e w,?_,e.injective.ne ne,?_⟩
  · ext l
    simp [reindex_apply,src,pick,Pi.single_apply,Equiv.symm_apply_eq]
  intro hp
  rw [inv_reindex]
  have eq : mass ((reindex e e (A⁻¹)).col (e a)) = mass ((A⁻¹).col a) := by
    simpa [mass,reindex_apply] using e.symm.sum_comp (fun j => |A⁻¹ j a|)
  rw [eq]
  exact bound hp

lemma unit_cofactor {U : Square n} {s : Fin n} (j : Fin n)
    (src : U s = pick s) (det : U.det = 1) :
    (U.updateRow s (pick j)).adjugate s s = 1 := by
  rw [adjugate_apply,updateRow_idem]
  change (U.updateRow s (pick s)).det = 1
  rw [← src,updateRow_eq_self,det]

/-- The source and terminal indices are distinct. The cofactor of the
replaced matrix is +1. The last conjunct proves Proposition 4. -/
theorem mixed_radix (L : List ℕ) (valid : Valid L k)
    (budget : cost L + 3 + 2*k ≤ n) (target : D < volume L) :
    ∃ (U : Square n) (s j : Fin n), Binary U ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) ∧
      U s = pick s ∧ j ≠ s ∧ Binary (U.updateRow s (pick j)) ∧
      (U.updateRow s (pick j)).det = (D:ℤ) ∧ (U.updateRow s (pick j)).adjugate s s = 1 ∧
      ((∀ d ∈ L, 2 ≤ d) → ∑ i ∈ univ.erase j, |U⁻¹ i s| ≤ 6*(D:ℤ)+2^(k+1)) := by
  obtain ⟨U,s,j,w,src,ne,bnd⟩ :=
    (finite_construction L valid.toOrder budget target).indices
  refine ⟨U,s,j,w.binary,w.det,w.entry,src,ne,replace_binary w,replace_value w,
    unit_cofactor _ src w.det,?_⟩
  intro hp
  have b := bnd hp
  change (∑ i, |U⁻¹ i s|) ≤ _ at b
  rw [← add_sum_erase _ _ (mem_univ j),w.entry,Int.abs_natCast] at b
  omega

lemma volume_pos (L : List ℕ) (valid : Valid L k) : 0 < volume L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons d L ih =>
    change 0 < d^(4*d-2) * volume L
    exact Nat.mul_pos (pow_pos (valid d (by simp)).2.1 _)
      (ih fun a ha => valid a (by simp [ha]))

theorem finite_endpoint (L : List ℕ) (valid : Valid L k)
    (budget : cost L + 3 + 2*k ≤ n) : volume L - 1 ≤ bStar n := by
  have pos := volume_pos L valid
  apply lower_bStar
  intro i hi
  exact (finite_construction L valid.toOrder budget (D:=i) (by omega)).realized

end
end BD
