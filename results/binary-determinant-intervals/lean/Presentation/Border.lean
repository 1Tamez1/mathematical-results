import Presentation.Residues

/-! Encoding a square integer matrix whose exceptional positions lie in
a few rows or columns, without changing its determinant or a chosen
entry of its inverse. Each exceptional line costs 2+2k binary variables. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X X ℤ} {s z : X} {D k : ℕ} {R C : Finset X}

lemma Drives.transpose {d : ℤ} (h : Drives M s z d) : Drives Mᵀ z s d := by
  obtain ⟨det,x,src,val⟩ := h
  have act : M⁻¹ *ᵥ pick s = x := by
    rw [← src,mulVec_mulVec,M.nonsing_inv_mul (by rw [det]; exact isUnit_one),one_mulVec]
  have dt : Mᵀ.det = 1 := (det_transpose _).trans det
  refine ⟨dt,Mᵀ⁻¹ *ᵥ pick z,?_,?_⟩
  · rw [mulVec_mulVec,Mᵀ.mul_nonsing_inv (by rw [dt]; exact isUnit_one),one_mulVec]
  rw [← transpose_nonsing_inv,← val,← act,pick,pick,mulVec_single_one,mulVec_single_one]
  rfl

lemma carry_drives (A : Matrix Y Y ℤ) (B : Matrix Y X ℤ) (T : Matrix X Y ℤ)
    (N : Matrix X X ℤ) (det : A.det = 1) {d : ℤ}
    (h : Drives (N-T*(A⁻¹*B)) s z d) :
    Drives (fromBlocks A B T N) (Sum.inr s) (Sum.inr z) d := by
  have un : IsUnit A.det := by rw [det]; exact isUnit_one
  letI : Invertible A := invertibleOfIsUnitDet A un
  obtain ⟨main,x,src,val⟩ := h
  refine ⟨?_,Sum.elim (-((A⁻¹*B) *ᵥ x)) x,?_,val⟩
  · rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,det,one_mul,Matrix.mul_assoc,main]
  rw [blocks_action,mulVec_neg,mulVec_mulVec,← Matrix.mul_assoc,
    A.mul_nonsing_inv un,Matrix.one_mul,neg_add_cancel,mulVec_neg,
    mulVec_mulVec,neg_add_eq_sub,pick_right]
  rw [sub_mulVec] at src
  rw [src]

structure Border (M : Matrix X X ℤ) (R C : Finset X) (k : ℕ) : Prop where
  bound : ∀ i j, |M i j| ≤ 2^k
  bits : ∀ i j, i ∉ R → j ∉ C → Bit (M i j)

omit [Fintype X] [DecidableEq X] in
lemma Border.transpose (h : Border M R C k) : Border Mᵀ C R k :=
  ⟨fun i j => h.bound j i,fun i j p q => h.bits j i q p⟩

lemma digit_bound {w : ℤ} (b : Bit w) (k : ℕ) : |w| ≤ 2^k := by
  have lo : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
  rcases b with rfl|rfl <;> norm_num; omega

def injectAt (a : Y) (j : X) : Matrix Y X ℤ :=
  of (fun i l => if l = j then pick a i else 0)

omit [Fintype Y] [Fintype X] in
lemma inject_bits (a : Y) (j : X) : Binary (injectAt a j) := by
  intro i l
  simp only [injectAt,of_apply]
  split
  · exact bit_pick _ _
  exact zero_bit

omit [Fintype X] in
lemma inject_inverse {A : Matrix Y Y ℤ} {x : Y → ℤ} {a : Y} (j : X)
    (det : A.det = 1) (src : A *ᵥ x = pick a) (i : Y) (l : X) :
    (A⁻¹ * injectAt a j) i l = if l = j then x i else 0 := by
  by_cases v : l = j
  · have eq : A⁻¹ *ᵥ pick a = x := by
      rw [← src,mulVec_mulVec,A.nonsing_inv_mul (by rw [det]; exact isUnit_one),one_mulVec]
    simp only [mul_apply,injectAt,of_apply,if_pos v]
    exact congrFun eq i
  simp [mul_apply,injectAt,v]

def cleared (M : Matrix X X ℤ) (j : X) : Matrix X X ℤ :=
  of (fun i l => if l = j then 0 else M i l)

omit [Fintype X] in
lemma recover_column {A : Matrix Y Y ℤ} {x : Y → ℤ} {a : Y} (j : X)
    (det : A.det = 1) (src : A *ᵥ x = pick a) (W : Matrix X Y ℤ)
    (val : ∀ i, ∑ h, W i h*x h = -M i j) :
    cleared M j - W*(A⁻¹*injectAt a j) = M := by
  ext i l
  by_cases h : l = j
  · subst l
    simp only [sub_apply,cleared,of_apply,if_true,mul_apply (M:=W),
      inject_inverse j det src,val,zero_sub,neg_neg]
  simp only [sub_apply,cleared,of_apply,if_neg h,mul_apply (M:=W),
    inject_inverse j det src,mul_zero,sum_const_zero,sub_zero]

omit [Fintype X] [Fintype Y] in
lemma retain_border {A : Matrix Y Y ℤ} {a : Y} (j : X) {W : Matrix X Y ℤ}
    (ab : Binary A) (wb : Binary W) (h : Border M R C k) :
    Border (fromBlocks A (injectAt a j) W (cleared M j))
      (R.map Function.Embedding.inr) ((C.erase j).map Function.Embedding.inr) k := by
  constructor
  · rintro (i|i) (l|l)
    · exact digit_bound (ab i l) k
    · exact digit_bound (inject_bits a j i l) k
    · exact digit_bound (wb i l) k
    simp only [fromBlocks_apply₂₂,cleared,of_apply]
    split
    · exact digit_bound zero_bit k
    exact h.bound i l
  rintro (i|i) (l|l) hr hc
  · exact ab i l
  · exact inject_bits a j i l
  · exact wb i l
  simp only [fromBlocks_apply₂₂,cleared,of_apply]
  split
  · exact zero_bit
  next v =>
    exact h.bits i l (fun t => hr (mem_map.mpr ⟨i,t,rfl⟩))
      (fun t => hc (mem_map.mpr ⟨l,mem_erase.mpr ⟨v,t⟩,rfl⟩))

lemma remove_column (b : Border M R C k) (h : Drives M s z D) (ne : C.Nonempty) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (A : Matrix T T ℤ)
        (a w : T) (F G : Finset T),
      Fintype.card T = 2+2*k+Fintype.card X ∧ F.card+G.card+1=R.card+C.card ∧
        Border A F G k ∧ Drives A a w D := by
  obtain ⟨j,hj⟩ := ne
  obtain ⟨Y,f,d,sz,A,x,a,ab,det,src,cov⟩ := bank k
  have chooseRows (i : X) : Covers x (-M i j) := by
    have v := abs_le.mp (b.bound i j)
    exact cov _ (by omega) (by omega)
  choose rows rb rv using chooseRows
  let W : Matrix X Y ℤ := of rows
  have wb : Binary W := rb
  refine ⟨Y ⊕ X,inferInstance,inferInstance,_,Sum.inr s,Sum.inr z,_,_,?_,?_,
    retain_border (a:=a) j ab wb b,carry_drives _ _ _ _ det ?_⟩
  · simp [sz]
  · simp only [card_map,card_erase_of_mem hj]
    have := card_pos.mpr (show C.Nonempty from ⟨j,hj⟩)
    omega
  rw [recover_column (M:=M) j det src W rv]
  exact h

theorem digits (b : Border M R C k) (h : Drives M s z D) :
    Realized ((R.card+C.card)*(2+2*k)+Fintype.card X) D := by
  generalize total : R.card+C.card = n
  induction n generalizing X with
  | zero =>
    have bits : Binary M := by
      have u : R = ∅ := card_eq_zero.mp (by omega)
      have v : C = ∅ := card_eq_zero.mp (by omega)
      exact fun i j => b.bits i j (by simp [u]) (by simp [v])
    have w := h.witness bits
    refine ⟨X,inferInstance,inferInstance,by simp,M,s,z,w,replace_binary w,replace_value w⟩
  | succ n ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨T,f,d,A,a,w,F,G,sz,u,b',h'⟩ := remove_column b h ne
      have v := ih b' h' (by omega)
      rwa [sz,← add_assoc,← Nat.succ_mul] at v
    have full : R.Nonempty := by
      have : C = ∅ := not_nonempty_iff_eq_empty.mp ne
      exact card_pos.mp (by simp [this] at total; omega)
    obtain ⟨T,f,d,A,a,w,F,G,sz,u,b',h'⟩ := remove_column b.transpose h.transpose full
    have v := ih b'.transpose h'.transpose (by omega)
    rwa [sz,← add_assoc,← Nat.succ_mul] at v

end
end Presentation.DetRange
