import Proof.SignedBorder

/-! A signed and centered version of the finite transfer. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {P : Matrix X X ℤ} {s j : X}
    {B d W : ℤ} {R C : Finset X} {k : ℕ}

theorem rounded_determinant (det : P.det = 1) (sz : Limits P s B)
    (nz : P⁻¹ j s ≠ 0) (hd : |d| ≤ W * |P⁻¹ j s|) :
    ∃ z : X → ℤ, (∀ y, 2 * |z y| ≤ 2*W + ((Fintype.card X:ℤ)-1)*B) ∧
      z ⬝ᵥ (P⁻¹).col s = d ∧ (P.updateRow s z).det = d := by
  obtain ⟨c,cs,bd⟩ := centered_row det sz nz hd
  refine ⟨translateRow P c,bd,?_,?_⟩
  · have act : P *ᵥ (P⁻¹).col s = pick s := by
      rw [← mulVec_single_one,mulVec_mulVec,P.mul_nonsing_inv (by rw [det]; exact isUnit_one),
        one_mulVec]
      rfl
    rw [translate_dot _ _ act,cs]
  rw [translateRow,det_updateRow_sum,cs,det,smul_eq_mul,mul_one]

lemma signed_inverse_interval (large : 1 ≤ W) (det : P.det = 1) (sz : Limits P s B)
    (bits : ∀ i j, i ≠ s → i ∉ R → j ∉ C → Bit (P i j))
    (small : B ≤ 2^k) (budget : 2*W + ((Fintype.card X:ℤ)-1)*B ≤ 2*2^k)
    (nz : P⁻¹ j s ≠ 0) (hd : |d| ≤ W * |P⁻¹ j s|) :
    Entry ((R.card+C.card+2)*(2+2*k)+(Fintype.card X+1)) d := by
  have one : |(1 : ℤ)| ≤ W * |P⁻¹ j s| := by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le large (abs_pos.mpr nz)
  obtain ⟨p,hp,pb⟩ := centered_row det sz nz one
  obtain ⟨q,hq,qb⟩ := centered_row det sz nz hd
  have b := aug_border sz small bits (u:=translateRow P p) (v:=translateRow P q)
    (fun i => by have := pb i; omega) (fun i => by have := qb i; omega)
  apply (signed_digits b (aug_drives det hp hq)).pad
  simp only [card_map,Fintype.card_sum,Fintype.card_unit]
  have h := card_rows (R:=R) (s:=s)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem signed_transfer {m : ℕ} (A : Rect m) (j : Fin (m+1))
    (R : Finset (Fin m)) (C : Finset (Fin (m+1))) {H : ℝ}
    (pr : Primitive A) (size : ∀ i l, |(A i l:ℝ)| ≤ H)
    (bits : ∀ i l, i ∉ R → l ∉ C → Bit (A i l))
    (pw : 1 ≤ W) (small : H ≤ 2^k) (budget : 2*(W:ℝ)+(m:ℝ)*H ≤ 2*2^k)
    (nz : (deleteColumn A j).det ≠ 0) (hd : |d| ≤ W * |(deleteColumn A j).det|) :
    Entry (frameOrder m R.card C.card k) d := by
  obtain ⟨x,det⟩ := (primitive_iff_join A).mp pr
  let P := joinRow A x
  let s := Fin.last m
  have lim : Limits P s ⌊H⌋ := by
    intro i hi l
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i =>
      unfold P
      rw [join_cast,Int.le_floor,Int.cast_abs]
      exact size i l
  have bi (i l : Fin (m+1)) (hi : i ≠ s) (ri : i ∉ R.map Fin.castSuccEmb)
      (cl : l ∉ C) : Bit (P i l) := by
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i =>
      unfold P
      rw [join_cast]
      exact bits i l (fun t => ri (mem_map.mpr ⟨i,t,rfl⟩)) cl
  have pay : 2*W+((Fintype.card (Fin (m+1)):ℤ)-1)*⌊H⌋ ≤ 2*2^k := by
    rw [Fintype.card_fin,Int.natCast_add,Int.natCast_one,add_sub_cancel_right,
      ← Int.cast_le (R:=ℝ)]
    push_cast
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)))
      budget
  have lo : ⌊H⌋ ≤ (2:ℤ)^k := by
    rw [←Int.cast_le (R:=ℝ)]
    push_cast
    exact (Int.floor_le _).trans small
  have inv : pick j = ∑ i, (P⁻¹) j i • P i := by
    ext i
    have v := congrArg (fun N : Square (m+1) => N j i)
      (P.nonsing_inv_mul (by rw [show P.det=1 from det]; exact isUnit_one))
    simpa [mul_apply,pick,Pi.single_apply,eq_comm] using v.symm
  have e : |(deleteColumn A j).det| = |P⁻¹ j s| := by
    have t : cof (joinRow A 0) s j = P⁻¹ j s := by
      unfold cof
      rw [show (joinRow A 0).updateRow s (pick j) = P.updateRow s (pick j) by
           unfold s P; rw [join_update,join_update], inv,det_updateRow_sum,
           show P.det=1 from det,smul_eq_mul,mul_one]
    rw [←t,signed_minor A,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have nz' : P⁻¹ j s ≠ 0 := abs_pos.mp (e ▸ (abs_pos.mpr nz))
  rw [e] at hd
  have h := signed_inverse_interval pw det lim bi lo pay nz' hd
  rw [card_map,Fintype.card_fin,add_comm ((_ + _ + 2)*(2+2*k))] at h
  exact h

end
end BD
