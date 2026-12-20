import Presentation.Gram

/-! Binary matrices for every integer in an explicit interval. A list
of radices specifies the blocks. The unit inverse certificate is included. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {k c d t u n m D : ℕ}

def Package (k c t : ℕ) :=
  ∃ (I Y Z : Type) (_ : Fintype I) (_ : Fintype Y) (_ : Fintype Z) (q : I → ℕ),
    Nonempty (Factor q Y Z) ∧ Fintype.card I + Fintype.card Y + Fintype.card Z = c ∧
    (∏ i, q i) = t ∧ (∀ i, 0 < q i) ∧ ∀ i, q i ≤ 2^k

lemma Package.join (a : Package k c t) (b : Package k d u) : Package k (c+d) (t*u) := by
  obtain ⟨I,X,Z,_,_,_,q,⟨F⟩,fc,ft,fp,fk⟩ := a
  obtain ⟨J,Y,W,_,_,_,r,⟨G⟩,gc,gu,gp,gk⟩ := b
  refine ⟨I ⊕ J,X ⊕ Y,Z ⊕ W,inferInstance,inferInstance,inferInstance,Sum.elim q r,
    ⟨F.append G⟩,?_,?_,?_,?_⟩
  · simp only [Fintype.card_sum]; omega
  · simp [Fintype.prod_sum_type,ft,gu]
  · rintro (i|j)
    · exact fp i
    exact gp j
  rintro (i|j)
  · exact fk i
  exact gk j

lemma nil (k : ℕ) : Package k 0 1 := by
  refine ⟨Empty,Empty,Empty,inferInstance,inferInstance,inferInstance,fun _ => 1,
    ⟨⟨0,0,0,binary_zero,binary_zero,binary_zero,fun i => nomatch i⟩⟩,?_⟩
  simp

lemma block (o : Order (4*d)) (p : 0 < d) (r : d ≤ 2^k) :
    Package k (8*d-1) (d^(4*d-2)) := by
  obtain ⟨X,f,sz,⟨H⟩⟩ := o
  refine ⟨Fin (4*d-2),X,Unit,inferInstance,f,inferInstance,fun _ => d,
    H.factor sz p,?_,?_,fun _ => p,fun _ => r⟩
  · simp [sz]; omega
  simp

lemma Package.realize (a : Package k c t) (lt : D < t) :
    Realized (c+3+2*k) D := by
  obtain ⟨I,X,Z,_,_,_,q,⟨F⟩,fc,ft,fp,fk⟩ := a
  let e := (Fintype.equivFin I).symm
  have prod : D < ∏ i, (q ∘ e) i := by
    change D < ∏ i, q (e i)
    rw [e.prod_comp,ft]; exact lt
  have h := interval (k:=k) (F.reindex e) (fun i => fp _) (fun i => fk _) prod
  exact (show Fintype.card Z + Fintype.card X + (2+2*k) + (Fintype.card I+1)
    = c+3+2*k by omega) ▸ h

lemma Realized.pad (r : Realized n D) (u : n ≤ m) : Realized m D := by
  obtain ⟨X,f,i,size,A,a,z,w,_⟩ := r
  let Y := Fin (m-n)
  let U := fromBlocks A (0 : Matrix X Y ℤ) 0 (1 : Matrix Y Y ℤ)
  have h : A *ᵥ ((A⁻¹).col a) = pick a := by
    rw [← mulVec_single_one,mulVec_mulVec,A.mul_nonsing_inv (by rw [w.det]; exact isUnit_one),
      one_mulVec]
    rfl
  have c : Witness U (Sum.inl a) (Sum.inl z) D := by
    apply inverse_witness (w:=Sum.elim ((A⁻¹).col a) 0)
    · exact binary_blocks w.binary binary_zero binary_zero binary_one
    · unfold U; rw [det_fromBlocks_zero₁₂,w.det,det_one,mul_one]
    · unfold U
      rw [blocks_action,h,zero_mulVec,zero_mulVec,add_zero,one_mulVec,add_zero,pick_left]
    exact w.entry
  refine ⟨X ⊕ Y,inferInstance,inferInstance,?_,U,_,_,c,replace_binary c,replace_value c⟩
  simp only [Y,Fintype.card_sum,Fintype.card_fin]; omega

def cost (L : List ℕ) := (L.map fun d => 8*d-1).sum
def volume (L : List ℕ) := (L.map fun d => d^(4*d-2)).prod

theorem pack (L : List ℕ)
    (valid : ∀ d ∈ L, Order (4*d) ∧ 0 < d ∧ d ≤ 2^k) :
    Package k (cost L) (volume L) := by
  induction L with
  | nil => exact nil k
  | cons d L h =>
    obtain ⟨o,p,r⟩ := valid d (by simp)
    exact (block o p r).join (h (fun j hj => valid j (by simp [hj])))

theorem determinant_interval (L : List ℕ)
    (valid : ∀ d ∈ L, Order (4*d) ∧ 0 < d ∧ d ≤ 2^k)
    (budget : cost L + 3 + 2*k ≤ n) (target : D < volume L) : Realized n D :=
  ((pack L valid).realize target).pad budget

theorem binary_interval (L : List ℕ)
    (valid : ∀ d ∈ L, (∃ i j : ℕ, d = 2^i * 12^j ∨ d = 3 * (2^i * 12^j)) ∧ d ≤ 2^k)
    (budget : cost L + 3 + 2*k ≤ n) (target : D < volume L) : Realized n D := by
  apply determinant_interval L _ budget target
  intro d hd
  obtain ⟨⟨i,j,h⟩,b⟩ := valid d hd
  refine ⟨?_,?_,b⟩
  · rcases h with rfl|rfl
    · rw [show 4*(2^i*12^j) = 2^(i+2)*12^j by ring]
      exact tensor_order _ _
    rw [show 4*(3*(2^i*12^j)) = 2^i*12^(j+1) by ring]
    exact tensor_order _ _
  rcases h with rfl|rfl <;> positivity

end
end Presentation.DetRange

