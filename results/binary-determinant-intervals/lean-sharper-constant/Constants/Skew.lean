import Constants.Cross
import Constants.ExplicitBanks

/-! Skew digit intervals for the uniform laws. A length-two bank
suffices for four symbols. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {h z d u v e : ℤ} {T H L J : ℕ}

lemma skew_divide (p : 0 < h) (ad : h-1 ≤ e) (bd : e ≤ h)
    (lo : 2*h ≤ d) (hi : d ≤ 2*h+2)
    (bound : |z| ≤ 2*h*(h+1)) :
    ∃ c : ℤ, -h-1 ≤ c ∧ c ≤ h ∧ -h-1 ≤ z+d*c+e ∧ z+d*c+e ≤ h := by
  let c := (h-z-e)/d
  have pos : 0 < d := by omega
  have a : d*c ≤ h-z-e := by
    have := Int.emod_nonneg (h-z-e) pos.ne'
    have := Int.mul_ediv_add_emod (h-z-e) d
    unfold c;omega
  have b : h-z-e < d*(c+1) := by
    have := Int.emod_lt_of_pos (h-z-e) pos
    have := Int.mul_ediv_add_emod (h-z-e) d
    unfold c;rw [mul_add,mul_one];omega
  have u := abs_le.mp bound
  have cut : -h-1 ≤ c := by
    by_contra! no
    have y := mul_le_mul_of_nonneg_left (show c+1 ≤ -h-1 by omega) pos.le
    nlinarith
  by_cases small : c ≤ h
  · rw [mul_add,mul_one] at b
    exact ⟨c,cut,small,by omega⟩
  have y := mul_le_mul_of_nonneg_left (show h ≤ c by omega) pos.le
  exact ⟨h,by omega,le_rfl,by nlinarith,by linarith⟩

lemma skew_vector {x : Y → ℤ}
    (cov : ∀ t : ℤ, -h-1 ≤ t → t ≤ h → ∃ b : ℤ, Bit b ∧ Presentation.DetRange.Covers x (b-t))
    (p : 0 < h) (u : |z| ≤ 2*h*(h+1)) :
    ∃ (b : ℤ) (w : Y → ℤ), (-h-1 ≤ b ∧ b ≤ h) ∧ (∀ j, -h-1 ≤ w j ∧ w j ≤ h) ∧
      ∑ j, w j*x j = b-z := by
  obtain ⟨a,ba,y,by',ey⟩ := cov (-h-1) le_rfl (by omega)
  obtain ⟨b,bb,v,bv,ev⟩ := cov h (by omega) le_rfl
  let d := a-(-h-1)-(b-h)
  let e := h-b
  unfold Bit at ba bb
  obtain ⟨c,cl,ch,l,r⟩ := skew_divide p (d:=d) (e:=e) (by unfold e;omega) (by unfold e;omega)
    (by unfold d;omega) (by unfold d;omega) u
  refine ⟨z+d*c+e,fun j => c*y j-(c+1)*v j,⟨l,r⟩,?_,?_⟩
  · intro j
    rcases by' j with t|t <;> rcases bv j with f|f <;> simp only [t,f,mul_one,mul_zero] <;> omega
  simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,ey,ev]
  unfold d e;ring

lemma raw_column (bank : SpanAt Y u v) (j : X) (size : ∀ i, u ≤ A i j ∧ A i j ≤ v)
    (bits : ∀ i l, l ≠ j → Bit (A i l)) :
    ∃ B : Matrix (Y ⊕ X) (Y ⊕ X) ℤ, Binary B ∧ Transport A B Sum.inr := by
  obtain ⟨D,x,bd,det,ab,cov⟩ := bank
  let a := D *ᵥ x
  have act : D *ᵥ x = a := rfl
  choose t bt w bw eq using fun i => cov _ (size i).1 (size i).2
  let W : Matrix X Y ℤ := of w
  let N := A.updateCol j t
  have reduced : N-W*(D⁻¹*feed a j) = A := by
    ext i l
    by_cases h : l = j
    · subst l
      simp only [sub_apply,N,updateCol_apply,if_true,mul_apply (M:=W),
        feed_inverse j det act, W,of_apply,eq]
      ring
    simp only [sub_apply,N,updateCol_apply,if_neg h,mul_apply (M:=W),
      feed_inverse j det act,mul_zero,sum_const_zero,sub_zero]
  refine ⟨_,binary_blocks bd (feed_bits ab j) bw ?_,transport_recover _ _ _ _ det reduced⟩
  intro i l
  unfold N;rw [updateCol_apply]
  split
  · exact bt i
  exact bits _ _ (by assumption)

def Skew (H L : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y),
    Fintype.card Y = L ∧ SpanAt Y (-(H:ℤ)-1) H

theorem skew_pair {x y : X → ℤ} (b : Binary A) (code : Skew H L) (ph : 0 < H)
    (hx : ∀ i, -(H:ℤ)-1 ≤ x i ∧ x i ≤ H) (hy : ∀ i, -(H:ℤ)-1 ≤ y i ∧ y i ≤ H)
    (hz : |z| ≤ 2*(H:ℤ)*(H+1)) : Issued (adjoin A x y z) L := by
  obtain ⟨Y,fy,dy,sz,keep⟩ := code
  obtain ⟨D,u,bd,det,ab,cov⟩ := keep
  have keep : SpanAt Y (-(H:ℤ)-1) H := ⟨D,u,bd,det,ab,cov⟩
  let a := D *ᵥ u
  have act : D *ᵥ u = a := rfl
  obtain ⟨v,f,vh,fh,fe⟩ := skew_vector cov (by positivity) hz
  choose t bt w bw eq using fun i => cov _ (hy i).1 (hy i).2
  let j : X ⊕ Unit := Sum.inr ()
  let W : Matrix (X ⊕ Unit) Y ℤ := Matrix.of (Sum.elim w (fun _ => f))
  let N := adjoin A x t v
  let M := fromBlocks D (feed a j) W N
  have reduced : N-W*(D⁻¹*feed a j) = adjoin A x y z := by
    ext (i|i) (l|l)
    · simp [mul_apply,feed_inverse j det act,j,N,adjoin,wide]
    · cases l
      simp only [sub_apply,mul_apply (M:=W),feed_inverse j det act,j,↓reduceIte,W,of_apply,
        Sum.elim_inl,eq]
      change t i - (t i - y i) = y i
      ring
    · simp [mul_apply,feed_inverse j det act,j,N,adjoin,rim]
    cases l
    simp only [sub_apply,mul_apply (M:=W),feed_inverse j det act,j,↓reduceIte,W,of_apply,
      Sum.elim_inr,fe]
    change v - (v-z) = z
    ring
  have range (i) : -(H:ℤ)-1 ≤ Mᵀ i (Sum.inr j) ∧ Mᵀ i (Sum.inr j) ≤ H := by
    rcases i with l|l|l
    · exact fh l
    · exact hx l
    exact vh
  have rest (i l) (ne : l ≠ Sum.inr j) : Bit (Mᵀ i l) := by
    rcases l with l|l|l
    · rcases i with i|i
      · exact bd _ _
      exact feed_bits ab j _ _
    · rcases i with i|i|i
      · exact bw l i
      · exact b _ _
      exact bt _
    exact (ne (by cases l;rfl)).elim
  obtain ⟨B,bb,tr⟩ := raw_column keep _ range rest
  have rev : Transport M Bᵀ Sum.inr := by simpa using tr.flip
  refine ⟨_,inferInstance,inferInstance,Bᵀ,Sum.inr ∘ Sum.inr,?_,?_,fun i l => bb l i,
    (transport_recover _ _ _ _ det reduced).comp rev⟩
  all_goals simp only [Fintype.card_sum];omega

lemma skew_start {D E : Matrix (Fin L) (Fin L) ℤ} {x : Fin L → ℤ}
    (test : LayerTest D E x 1 0 1 (-(H:ℤ)-1) H) : Skew H L := by
  have empty : SpanAt Empty (1*0) (1*1) := by
    refine ⟨1,0,binary_one,det_one,(fun i => nomatch i),?_⟩
    intro t l r
    exact ⟨t,by unfold Bit;omega,0,fun _ => zero_bit,by simp⟩
  have g := test.extend (h:=1) (by decide) (by decide) empty
  rw [one_mul,one_mul] at g
  exact ⟨_,inferInstance,inferInstance,by simp,g⟩

theorem skew2 : Skew 1 2 := by
  apply skew_start (D:=1) (E:=1) (x:=![1,1])
  unfold LayerTest Bit
  decide +kernel

theorem skew3 : Skew 2 3 := by
  apply skew_start (D:=Matrix.of ![![1,1,0],![0,1,0],![1,0,1]])
    (E:=Matrix.of ![![1,-1,0],![0,1,0],![-1,1,1]]) (x:=![-1,1,2])
  unfold LayerTest Bit
  decide +kernel

theorem skew4 : Skew 4 4 := by
  apply skew_start (D:=Matrix.of ![![0,1,1,0],
    ![1,0,1,0],
    ![1,1,0,1],
    ![0,1,0,1]])
    (E:=Matrix.of ![![0,0,1,-1],
    ![1,-1,1,-1],
    ![0,1,-1,1],
    ![-1,1,-1,2]])
    (x:=![-1,-2,2,3])
  unfold LayerTest Bit
  decide +kernel

theorem skew5 : Skew 8 5 := by
  apply skew_start (D:=Matrix.of ![![1,1,0,1,0],
    ![0,0,1,1,0],
    ![0,1,1,0,1],
    ![1,0,1,0,1],
    ![1,1,0,0,1]])
    (E:=Matrix.of ![![1,-1,0,1,-1],
    ![1,-1,1,0,-1],
    ![1,-1,1,1,-2],
    ![-1,2,-1,-1,2],
    ![-2,2,-1,-1,3]])
    (x:=![-2,-2,-3,4,5])
  unfold LayerTest Bit
  decide +kernel

end
end BD.Optim.Flex
