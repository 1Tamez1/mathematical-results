import Constants.Banks

/-! Any binary input vector can drive a Schur bank. Together with
the direct bit, this saves a coordinate over a unit input. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def SpanAt (X : Type) [Fintype X] [DecidableEq X] (u v : ℤ) :=
  ∃ (A : Matrix X X ℤ) (x : X → ℤ),
    Binary A ∧ A.det = 1 ∧ (∀ i, Bit ((A *ᵥ x) i)) ∧
    ∀ t : ℤ, u ≤ t → t ≤ v → ∃ b : ℤ, Bit b ∧ Presentation.DetRange.Covers x (b-t)

variable {u v z w q : ℤ}

lemma SpanAt.grow (h : SpanAt X u v) (lo : u ≤ z) (hi : z ≤ v)
    (all : ∀ t : ℤ, w ≤ t → t ≤ q → (u ≤ t ∧ t ≤ v) ∨ (u ≤ t+z ∧ t+z ≤ v)) :
    SpanAt (X ⊕ Unit) w q := by
  obtain ⟨A,x,ab,det,act,c⟩ := h
  obtain ⟨b,bb,y,yb,yv⟩ := c z lo hi
  let R : Matrix Unit X ℤ := of (fun _ j => y j)
  let t := Sum.elim x (fun _ : Unit => z)
  refine ⟨fromBlocks A 0 R 1,t,
    binary_blocks ab binary_zero (fun _ j => yb j) binary_one,?_,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,det,det_one,one_mul]
  · unfold t
    rw [blocks_action,zero_mulVec,add_zero,one_mulVec]
    rintro (i|i)
    · exact act _
    change Bit ((∑ j, y j*x j)+z)
    rw [yv,sub_add_cancel];exact bb
  intro i l r
  rcases all i l r with h|h
  · obtain ⟨a,p,k⟩ := c _ h.1 h.2
    exact ⟨a,p,by simpa only [zero_mul,sub_zero,neg_neg] using k.add (-z) zero_bit⟩
  obtain ⟨a,p,k⟩ := c _ h.1 h.2
  exact ⟨a,p,by simpa only [one_mul,sub_neg_eq_add,neg_neg,←sub_sub,sub_add_cancel] using (k.add (-z) one_bit)⟩

lemma SpanAt.fib (n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), Fintype.card Y = n ∧
      (SpanAt Y (-(Nat.fib n:ℤ)) (Nat.fib (n+1)) ∨
       SpanAt Y (-(Nat.fib (n+1):ℤ)) (Nat.fib n)) := by
  induction n with
  | zero =>
    refine ⟨Empty,inferInstance,inferInstance,by simp,Or.inl ?_⟩
    refine ⟨1,0,binary_one,det_one,(fun i => nomatch i),?_⟩
    rw [Nat.fib_zero,Nat.zero_add,Nat.fib_one,Nat.cast_zero,Nat.cast_one,neg_zero]
    intro t l r
    exact ⟨t,by unfold Bit;omega,0,fun _ => zero_bit,by simp⟩
  | succ n ih =>
    obtain ⟨Y,fi,de,hc,h⟩ := ih
    refine ⟨Y ⊕ Unit,inferInstance,inferInstance,by simp [hc],?_⟩
    rw [Nat.fib_add_two,Nat.cast_add]
    rcases h with h|h
    · exact Or.inr (h.grow (z:=(Nat.fib (n+1):ℤ)) (by omega) le_rfl (by omega))
    exact Or.inl (h.grow (z:=-(Nat.fib (n+1):ℤ)) le_rfl (by omega) (by omega))

theorem dense_codec {H L : ℕ} (p : 0 < L) (sz : H ≤ Nat.fib L) : Codec H L := by
  obtain ⟨Y,fi,de,hc,h⟩ := SpanAt.fib L
  have cmp : Nat.fib L ≤ Nat.fib (L+1) := Nat.fib_le_fib_succ
  rcases h with ⟨A,x,b,d,v,c⟩|⟨A,x,b,d,v,c⟩ <;>
    exact ⟨Y,fi,de,A,x,A *ᵥ x,hc,by omega,b,d,rfl,v,
      fun i m => c i (by have := abs_le.mp m;omega) (by have := abs_le.mp m;omega)⟩

end
end BD.Optim
