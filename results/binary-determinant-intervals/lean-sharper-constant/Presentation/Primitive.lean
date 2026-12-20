import Presentation.Border

/-! Any primitive rectangular integer frame with a large minor and only
a few exceptional lines yields a long initial interval of binary
determinants, with a binary unimodular inverse certificate for each.
The distinguished row s is a placeholder for a unimodular completion. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ} {s j : X}
    {B : ℤ} {R C : Finset X} {D k : ℕ}

def PrimitiveAt (A : Matrix X X ℤ) (s : X) :=
  ∃ w, (A.updateRow s w).det = 1

def augmented (A : Matrix X X ℤ) (s : X) (u v : X → ℤ) : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ :=
  fromBlocks (A.updateRow s u) 0 (of (fun _ i => -v i)) 1

lemma aug_drives {d : ℤ} {p q : X → ℤ} (det : A.det = 1) (sp : p s = 1) (sq : q s = d) :
    Drives (augmented A s (translateRow A p) (translateRow A q)) (Sum.inl s) (Sum.inr ()) d := by
  let x := A⁻¹ *ᵥ pick s
  have act : A *ᵥ x = pick s := by
    unfold x
    rw [mulVec_mulVec,A.mul_nonsing_inv (by rw [det]; exact isUnit_one),one_mulVec]
  have z : A.updateRow s (translateRow A p) *ᵥ x = pick s := by
    rw [updateRow_mulVec,translate_dot _ _ act,sp,act]
    ext i
    by_cases v : i = s
    · subst i; simp [pick]
    simp [Function.update,v]
  have e : (of (fun (_ : Unit) i => -translateRow A q i)) *ᵥ x +
      (fun _ : Unit => d) = 0 := by
    ext i
    change (-translateRow A q) ⬝ᵥ x + d = 0
    rw [neg_dotProduct,translate_dot _ _ act,sq,neg_add_cancel]
  unfold augmented
  refine ⟨?_,Sum.elim x (fun _ => d),?_,rfl⟩
  · rw [det_fromBlocks_zero₁₂,translateRow,det_updateRow_sum,sp,det,one_smul,det_one,one_mul]
  rw [blocks_action,z,zero_mulVec,add_zero,one_mulVec,e,pick_left]

def borderRows (R : Finset X) (s : X) : Finset (X ⊕ Unit) :=
  insert (Sum.inr ()) ((insert s R).map Function.Embedding.inl)

omit [Fintype X] in
lemma card_rows : (borderRows R s).card ≤ R.card + 2 := by
  apply (card_insert_le _ _).trans
  rw [card_map]
  exact Nat.add_le_add_right (card_insert_le _ _) 1

omit [Fintype X] in
lemma aug_border {u v : X → ℤ} (sz : Limits A s B) (lo : B ≤ 2^k)
    (bits : ∀ i j, i ≠ s → i ∉ R → j ∉ C → Bit (A i j))
    (small : ∀ i, |u i| ≤ 2^k) (bound : ∀ i, |v i| ≤ 2^k) :
    Border (augmented A s u v) (borderRows R s) (C.map Function.Embedding.inl) k := by
  constructor
  · rintro (i|i) (l|l)
    · simp only [augmented,fromBlocks_apply₁₁,updateRow_apply]
      split
      · exact small _
      next ne => exact (sz i ne l).trans lo
    · exact digit_bound zero_bit k
    · change |-v l| ≤ _
      rw [abs_neg]
      exact bound l
    exact digit_bound (binary_one i l) k
  rintro (i|i) (l|l) hr hc
  · have ne : i ∉ insert s R := fun t => hr (mem_insert_of_mem
        (mem_map.mpr ⟨i,t,rfl⟩))
    simp only [mem_insert,not_or] at ne
    rw [augmented,fromBlocks_apply₁₁,updateRow_apply,if_neg ne.1]
    exact bits i l ne.1 ne.2 (fun t => hc (mem_map.mpr ⟨l,t,rfl⟩))
  · exact zero_bit
  · exact (hr (mem_insert_self _ _)).elim
  exact binary_one i l

lemma inverse_interval {W : ℤ} (large : 1 ≤ W) (det : A.det = 1) (sz : Limits A s B) (nn : 0 ≤ B)
    (bits : ∀ i j, i ≠ s → i ∉ R → j ∉ C → Bit (A i j))
    (pow : W + Fintype.card X * B ≤ 2^k)
    (nz : (A⁻¹) j s ≠ 0) (hd : (D : ℤ) ≤ W * |(A⁻¹) j s|) :
    Realized ((R.card+C.card+2)*(2+2*k)+(Fintype.card X+1)) D := by
  have unit : |(1 : ℤ)| ≤ |(A⁻¹) j s| := by rw [abs_one]; exact abs_pos.mpr nz
  obtain ⟨p,hp,pb⟩ := short_row det sz nn nz unit
  obtain ⟨q,hq,qb⟩ := scaled_row (W:=W) det sz nn nz
    (show |(D:ℤ)| ≤ W * |(A⁻¹) j s| by rwa [abs_of_nonneg (Int.natCast_nonneg D)])
  have lo : B ≤ 2^k := by
    have card : (1:ℤ) ≤ Fintype.card X := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty X from ⟨s⟩)
    have low := mul_le_mul_of_nonneg_right card nn
    omega
  have b := aug_border sz lo bits (fun i => (pb i).trans (by omega)) (fun i => (qb i).trans pow)
  have res := digits b (aug_drives det hp hq)
  refine res.pad ?_
  simp only [card_map,Fintype.card_sum,Fintype.card_unit]
  have h := card_rows (R:=R) (s:=s)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem scaled_primitive_interval {W : ℤ} (large : 1 ≤ W) (pr : PrimitiveAt A s) (sz : Limits A s B) (nn : 0 ≤ B)
    (bits : ∀ i j, i ≠ s → i ∉ R → j ∉ C → Bit (A i j))
    (pow : W + Fintype.card X * B ≤ 2^k)
    (nz : (A.updateRow s (pick j)).det ≠ 0) (hd : (D : ℤ) ≤ W * |(A.updateRow s (pick j)).det|) :
    Realized ((R.card+C.card+2)*(2+2*k)+(Fintype.card X+1)) D := by
  obtain ⟨w,det⟩ := pr
  let M := A.updateRow s w
  have un : IsUnit M.det := by rw [show M.det=1 from det]; exact isUnit_one
  have inv : pick j = ∑ i, (M⁻¹) j i • M i := by
    ext i
    have v := congrArg (fun N : Matrix X X ℤ => N j i) (M.nonsing_inv_mul un)
    simpa [mul_apply,pick,Pi.single_apply,eq_comm] using v.symm
  have key : (A.updateRow s (pick j)).det = (M⁻¹) j s := by
    have row : A.updateRow s (pick j) = M.updateRow s (pick j) := by
      ext i l
      simp only [M,updateRow_apply]
      split <;> simp
    rw [row,inv,det_updateRow_sum,show M.det=1 from det,smul_eq_mul,mul_one]
  rw [key] at nz hd
  refine inverse_interval large det (B:=B) ?_ nn (R:=R) (C:=C) ?_ pow nz hd
  · intro i ne y
    rw [updateRow_apply,if_neg ne]
    exact sz i ne y
  intro i l ne a b
  rw [updateRow_apply,if_neg ne]
  exact bits i l ne a b

theorem primitive_interval (pr : PrimitiveAt A s) (sz : Limits A s B) (nn : 0 ≤ B)
    (bits : ∀ i j, i ≠ s → i ∉ R → j ∉ C → Bit (A i j))
    (pow : 1 + Fintype.card X * B ≤ 2^k)
    (nz : (A.updateRow s (pick j)).det ≠ 0) (hd : (D : ℤ) ≤ |(A.updateRow s (pick j)).det|) :
    Realized ((R.card+C.card+2)*(2+2*k)+(Fintype.card X+1)) D :=
  scaled_primitive_interval (W:=1) le_rfl pr sz nn bits pow nz (by rwa [one_mul])

end
end Presentation.DetRange

