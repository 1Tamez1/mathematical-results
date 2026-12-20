import Constants.OneCorner
import Constants.ScalarFrame

/-! The one-scalar form of the frame transfer. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m n T k D : ℕ}
    {A : Matrix X X ℤ}

lemma one_cell {r c : X → ℕ} {u v i j : X} (p : Fits (r u) (-1))
    (h : ExceptRow A r c u {v}) (a : Entry k (A u v))
    (pr : PrimitiveAt A i) (dt : (D:ℤ) ≤ |cof A i j|) :
    Frame D (Fintype.card X+k+budget r c) := by
  obtain ⟨B,hB,lB,_⟩ := substitute (S:=∅) p h a
  have lb : Labeled B (upCost k r) (upCost k c) := by
    simpa [Labeled,ExceptRow] using lB
  apply pack_frame (j:=Sum.inr j) lb (hB.primitive pr) (by rwa [hB.cofactor])
  rw [up_budget,Fintype.card_sum,Fintype.card_fin];omega

theorem solo_frame (hm : 65536 ≤ m) (h : Sound A m 1)
    (hi : 20*Fintype.card X ≤ 21*m) (hd : (D:ℤ) ≤ |A.det|)
    (ht : 8*(Fintype.card X+2) ≤ T) (ub : T ≤ 9*m) (small : ∀ t < T, Entry k (t:ℕ)) :
    Frame D (Fintype.card X+33+k) := by
  haveI : NeZero T := ⟨by omega⟩
  obtain ⟨C,x,w,hc,hx,ls,pr,dt⟩ := one_corner hm h.tame hi ht ub
  let B := (BD.start A C).updateRow (Sum.inr true) (corners x w)
  have cd : Codec 2048 15 := (growth8 (by decide) stage7).weaken (by decide)
  have f : Fits (rowFee X 15 (Sum.inr true)) (-1) := ⟨2048,cd,by decide⟩
  have l : ExceptRow B (rowFee X 15) (colCost X) (Sum.inr true) {Sum.inr false} := by
    intro i j
    unfold B; rw [updateRow_apply]
    split
    next eq =>
      subst i
      intro _
      cases j with
      | inl j => exact Or.inl ⟨2048,cd,hx j⟩
      | inr j =>
        cases j
        · exact Or.inr (Or.inr ⟨rfl,mem_singleton_self _⟩)
        left
        refine ⟨2048,cd,?_⟩
        change |((w true).val:ℤ)| ≤ 2048
        rw [abs_of_nonneg (by positivity)]; omega
    next ne =>
      intro hh
      rcases i with i|i <;> rcases j with j|j
      · exact (hh (h.binary _ _)).elim
      · exact Or.inr (Or.inl ⟨40,stage8.weaken (by decide),hc i j⟩)
      · exact (hh zero_bit).elim
      exact (hh (binary_one i j)).elim
  have a : Entry k (B (Sum.inr true) (Sum.inr false)) := by
    unfold B;rw [updateRow_self]
    exact small _ (w false).isLt
  have q := one_cell f l a pr (hd.trans dt)
  have e : budget (rowFee X 15) (colCost X) = 31 := by
    simp [budget,rowFee,colCost,Fintype.sum_sum_type]
  rw [Fintype.card_sum,Fintype.card_bool,e] at q
  exact q.pad (by omega)

def soloSize (n k : ℕ) := principal (n+44)+33+k
def soloOrder (n k : ℕ) :=
  soloSize n k+2+2*least (pairHeight (soloSize n k))

theorem build_solo (hn : 65536 ≤ n) (small : ∀ t < target (n+44), Entry k (t:ℕ)) :
    Frame (M n) (soloSize n k) := by
  have hm : 65536 ≤ n+44 := by omega
  obtain ⟨X,f,d,A,h,sz,big⟩ := core hm (retain44 hn)
  have v := principal_bound hm
  exact (solo_frame hm h (by omega) big (by unfold target;omega)
    (by unfold target;omega) small).pad (by unfold soloSize;omega)

theorem via_one (hn : 65536 ≤ n) (small : ∀ t < target (n+44), Entry k (t:ℕ)) :
    Covers n (soloOrder n k) :=
  (build_solo hn small).shared (pair_charge (by unfold soloSize;omega)) (least_ok _)

end
end BD.Optim.Fast
