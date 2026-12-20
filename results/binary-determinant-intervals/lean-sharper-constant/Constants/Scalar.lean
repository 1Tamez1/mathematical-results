import Constants.FastCaps
import Proof.Explicit

/-! A realized integer substitutes for a scalar via one extra
Schur block. The only new non-bit symbol is −1 in a row whose
fixed tariff was already purchased. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {k t m' T : ℕ} {u v : X} {r c : X → ℕ} {S : Finset X}

def ExceptRow (A : Matrix X X ℤ) (r c : X → ℕ) (u : X) (S : Finset X) :=
  ∀ i j, ¬Bit (A i j) → Fits (r i) (A i j) ∨ Fits (c j) (A i j) ∨ (i=u ∧ j ∈ S)

def upCost (k : ℕ) (r : X → ℕ) : Fin k ⊕ X → ℕ := Sum.elim (fun _ => 0) r

lemma up_budget (k : ℕ) (r c : X → ℕ) : budget (upCost k r) (upCost k c) = budget r c := by
  simp [budget,upCost,Fintype.sum_sum_type]

lemma substitute (p : Fits (r u) (-1)) (h : ExceptRow A r c u (insert v S))
    (a : Entry k (A u v)) :
    ∃ B : Matrix (Fin k ⊕ X) (Fin k ⊕ X) ℤ, Transport A B Sum.inr ∧
      ExceptRow B (upCost k r) (upCost k c) (Sum.inr u) (S.map Function.Embedding.inr) ∧
      ∀ j, j ≠ v → B (Sum.inr u) (Sum.inr j) = A u j := by
  obtain ⟨D,s,j,b,d,entry,_⟩ := a
  let W : Matrix X (Fin k) ℤ := of (fun i l => if i=u ∧ l=j then -1 else 0)
  let N := A.updateRow u (Function.update (A u) v 0)
  have cut : N-W*(D⁻¹*injectAt s v) = A := by
    ext i l
    have e : (W*(D⁻¹*injectAt s v)) i l = if i=u ∧ l=v then -(A u v) else 0 := by
      by_cases t : i=u
      · simp [mul_apply,W,t,injectAt,pick,Pi.single_apply,entry]
      simp [mul_apply,W,t]
    rw [sub_apply,e]
    by_cases hi : i=u <;> by_cases hj : l=v <;> simp [N,updateRow_apply,hi,hj]
  refine ⟨_,transport_recover _ _ _ _ d cut,?_,?_⟩
  · rintro (i|i) (l|l) ne
    · exact (ne (b i l)).elim
    · exact (ne (inject_bits s v _ _)).elim
    · by_cases eq : i=u ∧ l=j
      · left;simpa [W,upCost,eq,eq.1,eq.2] using p
      exact (ne (show Bit (W i l) by simp [W,eq,Bit])).elim
    change ¬Bit (N i l) at ne
    have away : ¬(i=u ∧ l=v) := by
      rintro ⟨rfl,rfl⟩
      exact ne (by simp [N,Bit])
    have e : N i l = A i l := by
      by_cases q : i=u
      · simp [N,q,Function.update_of_ne (show l≠v from fun t => away ⟨q,t⟩)]
      simp [N,q]
    rw [e] at ne
    rw [fromBlocks_apply₂₂,e]
    rcases h i l ne with y|y|⟨t,m⟩
    · exact Or.inl y
    · exact Or.inr (Or.inl y)
    exact Or.inr (Or.inr ⟨congrArg Sum.inr t,
      mem_map.mpr ⟨l,(mem_insert.mp m).resolve_left (fun q => away ⟨t,q⟩),rfl⟩⟩)
  intro j hj
  simp [N,hj]

lemma two_cells {w i j : X} {D : ℕ} (p : Fits (r u) (-1))
    (h : ExceptRow A r c u {v,w}) (ne : w ≠ v)
    (a : Entry k (A u v)) (b : Entry k (A u w))
    (pr : PrimitiveAt A i) (dt : (D:ℤ) ≤ |cof A i j|) :
    Frame D (Fintype.card X+2*k+budget r c) := by
  obtain ⟨B,hB,lB,e⟩ := substitute (S:={w}) p h a
  rw [map_singleton] at lB
  have g : Entry k (B (Sum.inr u) (Sum.inr w)) := (e w ne).symm ▸ b
  obtain ⟨C,hC,lC,_⟩ := substitute (r:=upCost k r) (S:=∅) (u:=Sum.inr u) (v:=Sum.inr w)
    p lB g
  have tr := hB.comp hC
  have lb : Labeled C (upCost k (upCost k r)) (upCost k (upCost k c)) := by
    simpa [Labeled,ExceptRow] using lC
  apply pack_frame (j:=Sum.inr (Sum.inr j)) lb (tr.primitive pr) (by simpa only [Function.comp_apply,hC.cofactor,hB.cofactor] using dt)
  rw [up_budget,up_budget,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin];omega

end
end BD.Optim
