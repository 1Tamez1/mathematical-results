import Constants.Coins

/-! Transform a large triangular response into a complete interval.
All coordinates, including the final observation, may take short signed inputs. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {H k D : ℕ}

theorem transmit (code : Codec H k) {U : Matrix X X ℤ} {x : X → ℤ} {j : X}
    (b : Binary U) (t : U.det=1) (v : x j=D)
    (bound : ∀ i, |(U *ᵥ x) i| ≤ H) :
    Realized (Fintype.card X+k+1) D := by
  obtain ⟨Y,f,d,h,A,y,a,ba,ta,act,reach⟩ := Radix.codec_range code
  have pickers (i : X) : Presentation.DetRange.Covers y (-(U *ᵥ x) i) := by
    have := abs_le.mp (bound i)
    exact reach _ (by omega) (by omega)
  choose rows bits val using pickers
  let R : Matrix X Y ℤ := of rows
  let B := fromBlocks A 0 R U
  have run : Drives B (Sum.inl a) (Sum.inr j) D := by
    refine ⟨by rw [show B = _ from rfl,det_fromBlocks_zero₁₂,ta,t,one_mul],Sum.elim y x,?_,v⟩
    have z : R *ᵥ y + U *ᵥ x = 0 := by
      ext i
      change (∑ l, rows i l * y l) + _ = 0
      rw [val,neg_add_cancel]
    unfold B;rw [blocks_action,act,zero_mulVec,add_zero,z,pick_left]
  have ok := run.witness (binary_blocks ba binary_zero bits b)
  refine ⟨_,inferInstance,inferInstance,?_,B,_,_,ok,replace_binary ok,replace_value ok⟩
  rw [Fintype.card_sum,h];omega

theorem readout (code : Codec H k) {A : Matrix X X ℤ} {r x : X → ℤ}
    (hp : 0 < Fintype.card X) (b : Binary A) (u : IsUnit A.det)
    (br : ∀ i, Bit (r i)) (bound : ∀ i, |(A *ᵥ x) i| ≤ H)
    (final : |(D:ℤ)+r ⬝ᵥ x| ≤ H) :
    Realized (Fintype.card X+k+2) D := by
  let B := adjoin A r 0 1
  let y := rim x D
  have bb : Binary B := by
    rintro (i|i) (j|j)
    · exact b _ _
    · exact zero_bit
    · exact br _
    exact one_bit
  have un : IsUnit B.det := by
    have e : B = fromBlocks A 0 (col1 r)ᵀ (1 : Matrix Unit Unit ℤ) := by
      ext (i|i) (j|j) <;> simp [B,adjoin,col1,rim,wide]
    rw [e,det_fromBlocks_zero₁₂,det_one,mul_one];exact u
  have bd : ∀ i, |(B *ᵥ y) i| ≤ H := by
    rintro (i|i)
    · simpa [B,y,adjoin,rim,wide,col1,mulVec,dotProduct,Fintype.sum_sum_type] using bound i
    simpa [B,y,adjoin,rim,wide,col1,mulVec,dotProduct,Fintype.sum_sum_type,add_comm] using final
  obtain ⟨V,bv,dv,vs⟩ := orient_bank (P:=fun z => |z|≤(H:ℤ)) bb (B.mul_nonsing_inv un)
    (by rw [Fintype.card_sum,Fintype.card_unit];omega) bd
  have e : Fintype.card X + k + 2 = Fintype.card (X ⊕ Unit)+k+1 := by simp;omega
  rw [e]
  exact transmit code bv dv (x:=y) (j:=Sum.inr ()) rfl vs

variable {I : Type} [Fintype I] [LinearOrder I] {C E : Matrix I I ℤ} {p z : I → ℤ} {j : I}

theorem circuit [Nonempty I] (code : Codec H k)
    (unit : ∀ i, |C i i|=1) (low : ∀ i j, i<j → C i j=0)
    (b : ∀ i j, |C i j| ≤ 2*(H:ℤ)) (s : ∀ i, |p i| ≤ 2*(H:ℤ))
    (det : E.det=1) (bin : Binary (C * E)) (out : ∀ i, Bit ((p ᵥ* E) i))
    (route : ∀ i, |(C *ᵥ z) i| ≤ 1) (high : (D:ℤ) ≤ H*(1+|p ⬝ᵥ z|)) :
    Realized (Fintype.card I+k+2) D := by
  have tr : C.BlockTriangular OrderDual.toDual := low
  have un : IsUnit C.det := by
    have e : |C.det| = 1 := by
      rw [det_of_lowerTriangular _ tr,Finset.abs_prod]
      exact prod_eq_one fun i _ => unit i
    exact Int.isUnit_iff.mpr (abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp e)
  let w := p ᵥ* C⁻¹
  have eq : w ᵥ* C = p := by
    unfold w;rw [vecMul_vecMul,C.nonsing_inv_mul un,vecMul_one]
  have large : |p ⬝ᵥ z| ≤ ∑ i, |w i| := by
    rw [←eq,←dotProduct_mulVec,dotProduct]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (route i)
  have big : |(D:ℤ)| ≤ (H:ℤ)*(1+∑ i, |w i|) := by
    rw [Int.abs_natCast]
    exact high.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl large) (by positivity))
  obtain ⟨d,hd,td⟩ := coins w (coin_growth unit low b s eq) big
  have inv : IsUnit (C*E).det := by rw [det_mul,det,mul_one];exact un
  let x := (C*E)⁻¹ *ᵥ (-d)
  have act : (C*E) *ᵥ x = -d := by
    unfold x;rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,one_mulVec]
  apply readout (x:=x) code Fintype.card_pos bin inv out
  · intro i;rw [act,Pi.neg_apply,abs_neg];exact hd _
  rw [←eq,vecMul_vecMul,←dotProduct_mulVec,act,dotProduct_neg,←sub_eq_add_neg]
  exact td


end
end BD.Optim.Cube
