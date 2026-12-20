import Constants.Scalar

/-! The two corners are prescribed by arbitrary witnessed intervals.
All other exceptional lines have constant height. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m n T k D : ℕ}
    {A : Matrix X X ℤ}

lemma Sound.tame {d : ℕ} (h : Sound A m d) : Tame A m d := by
  have le : firstWidth m ≤ protectedWidth m := by unfold firstWidth protectedWidth;omega
  exact ⟨h.low,h.binary,h.nz,⟨fun p v b x => le.trans (h.dist.1 p v b x),
    fun p v b x => le.trans (h.dist.2 p v b x)⟩,h.defic⟩

def colCost (X : Type) : X ⊕ Bool → ℕ := Sum.elim (fun _ => 0) (fun _ => 8)

theorem scalar_frame (hm : 65536 ≤ m) (h : Sound A m 1)
    (hi : 20*Fintype.card X ≤ 21*m) (hd : (D:ℤ) ≤ |A.det|)
    (ht : 8*(Fintype.card X+2) ≤ T) (small : ∀ t < T, Entry k (t:ℕ)) :
    Frame D (Fintype.card X+22+2*k) := by
  haveI : NeZero T := ⟨by omega⟩
  obtain ⟨C,x,w,hc,hx,pr,dt⟩ := two_scalar_frame (by omega) h.tame hi ht
  let B := (BD.start A C).updateRow (Sum.inr true) (corners x w)
  have f : Fits (rowFee X 4 (Sum.inr true)) (-1) :=
    ⟨4,show Codec 4 4 from stage4,by decide⟩
  have l : ExceptRow B (rowFee X 4) (colCost X) (Sum.inr true)
      {Sum.inr false,Sum.inr true} := by
    intro i j
    unfold B; rw [updateRow_apply]
    split
    next eq =>
      subst i
      intro _
      cases j with
      | inl j => exact Or.inl ⟨4,stage4,hx j⟩
      | inr j => right;right;cases j <;> simp
    next ne =>
      intro hh
      rcases i with i|i <;> rcases j with j|j
      · exact (hh (h.binary _ _)).elim
      · exact Or.inr (Or.inl ⟨40,stage8.weaken (by decide),hc i j⟩)
      · exact (hh zero_bit).elim
      exact (hh (binary_one i j)).elim
  have two (j : Bool) : Entry k (B (Sum.inr true) (Sum.inr j)) := by
    unfold B;rw [updateRow_self]
    exact small _ (w j).isLt
  have q := two_cells f l (by simp) (two false) (two true) pr (hd.trans dt)
  have e : budget (rowFee X 4) (colCost X) = 20 := by
    simp [budget,rowFee,colCost,Fintype.sum_sum_type]
  rw [Fintype.card_sum,Fintype.card_bool,e] at q
  exact q.pad (by omega)

def target (m : ℕ) := 8*(principal m+2)
def squareFrame (n k : ℕ) := principal (n+44)+22+2*k
def twoOrder (n k : ℕ) :=
  squareFrame n k+2+2*least (pairHeight (squareFrame n k))

theorem build_two (hn : 65536 ≤ n) (small : ∀ t < target (n+44), Entry k (t:ℕ)) :
    Frame (M n) (squareFrame n k) := by
  have hm : 65536 ≤ n+44 := by omega
  obtain ⟨X,f,d,A,h,sz,big⟩ := core hm (retain44 hn)
  have v := principal_bound hm
  exact (scalar_frame hm h (by omega) big (by unfold target;omega) small).pad
    (by unfold squareFrame;omega)

theorem via_two (hn : 65536 ≤ n) (small : ∀ t < target (n+44), Entry k (t:ℕ)) :
    Covers n (twoOrder n k) :=
  (build_two hn small).shared (pair_charge (by unfold squareFrame;omega)) (least_ok _)

end
end BD.Optim.Fast
