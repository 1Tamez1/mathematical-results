import Constants.Affine

/-! A short integer certificate for whole blocks of digits. The sign of
the determinant can be corrected by swapping two equations. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {Y : Type} [Fintype Y] [DecidableEq Y] {D E : Matrix Y Y ℤ}
  {x : Y → ℤ} {u v l r h : ℤ}

lemma orient_bank {P : ℤ → Prop} (d : Binary D) (inv : D*E=1) (size : 2 ≤ Fintype.card Y)
    (b : ∀ i, P ((D *ᵥ x) i)) : ∃ U : Matrix Y Y ℤ, Binary U ∧ U.det=1 ∧ ∀ i, P ((U *ᵥ x) i) := by
  have det : IsUnit D.det := by
    have e : D.det * E.det = 1 := by rw [←det_mul,inv,det_one]
    exact isUnit_of_mul_eq_one _ _ e
  rcases Int.isUnit_iff.mp det with t|t
  · exact ⟨D,d,t,b⟩
  let e := (Fintype.equivFin Y).symm
  let i := e ⟨0,by omega⟩
  let j := e ⟨1,by omega⟩
  have ne : i ≠ j := by unfold i j;exact e.injective.ne (by simp)
  let σ := Equiv.swap i j
  refine ⟨D.submatrix σ id,fun i j => d _ _,?_,fun i => b (σ i)⟩
  rw [det_permute,t,Equiv.Perm.sign_swap ne];norm_num

def Reach (x : Y → ℤ) (u v l r : ℤ) :=
  ∀ t : ℤ, l ≤ t → t ≤ r → ∃ w : Y → ℤ, (∀ i, Bit (w i)) ∧
    u ≤ t + ∑ i, w i*x i ∧ t + ∑ i, w i*x i ≤ v

lemma SpanAt.extend (old : SpanAt X u v) (d : Binary D) (det : D.det=1)
    (act : ∀ i, u ≤ (D *ᵥ x) i ∧ (D *ᵥ x) i ≤ v) (reach : Reach x u v l r) :
    SpanAt (X ⊕ Y) l r := by
  obtain ⟨A,z,ba,da,bz,c⟩ := old
  choose b bb w bw ew using fun i => c _ (act i).1 (act i).2
  let W : Matrix Y X ℤ := of w
  refine ⟨fromBlocks A 0 W D,Sum.elim z x,binary_blocks ba binary_zero bw d,?_,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,da,det,one_mul]
  · rw [blocks_action,zero_mulVec,add_zero]
    rintro (i|i)
    · exact bz _
    change Bit ((∑ j, w i j*z j)+(D *ᵥ x) i)
    rw [ew,sub_add_cancel];exact bb _
  intro t t1 t2
  obtain ⟨y,by',yl,yh⟩ := reach t t1 t2
  obtain ⟨a,p,q,bq,eq⟩ := c _ yl yh
  refine ⟨a,p,Sum.elim q y,?_,?_⟩
  · rintro (i|i)
    · exact bq i
    exact by' i
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eq]
  ring

def scan (s : ℤ) : {k : ℕ} → (Fin k → ℤ) → ℤ → ℤ → ℤ × ℤ
  | 0,_,u,v => (u,v)
  | k+1,q,u,v => if |q 0| ≤ v-u+s then
      scan s (fun i : Fin k => q i.succ) (u-max (q 0) 0) (v-min (q 0) 0)
    else (1,0)

lemma widen {z t : ℤ} (_lo : u ≤ v) (size : |z| ≤ v-u+1)
    (a : u-max z 0 ≤ t) (b : t ≤ v-min z 0) :
    ∃ i : ℤ, Bit i ∧ u ≤ t+i*z ∧ t+i*z ≤ v := by
  by_cases on : u ≤ t ∧ t ≤ v
  · exact ⟨0,zero_bit,by simpa using on⟩
  exact ⟨1,one_bit,by rw [one_mul];have := abs_le.mp size;omega⟩

lemma checked_scan {s : ℤ} (sh : 0 < h) (slack : h*s ≤ 1) (x : Fin n → ℤ)
    (lo : u ≤ v) :
    Reach (h • x) (h*u) (h*v) (h*(scan s x u v).1) (h*(scan s x u v).2) := by
  induction n generalizing u v with
  | zero =>
    intro t a b
    exact ⟨0,fun _ => zero_bit,by simpa [scan] using And.intro a b⟩
  | succ k ih =>
    rw [scan]
    split
    next size =>
      let q := fun i : Fin k => x i.succ
      let g := u-max (x 0) 0
      let f := v-min (x 0) 0
      have z := ih (u:=g) (v:=f) q (by unfold g f;omega)
      intro t a b
      obtain ⟨w,wb,wl,wh⟩ := z t a b
      have small : |h*x 0| ≤ h*v-h*u+1 := by
        rw [abs_mul,abs_of_pos sh]
        nlinarith only [mul_le_mul_of_nonneg_left size sh.le,slack]
      have ge : h*g = h*u-max (h*x 0) 0 := by
        unfold g;rw [mul_sub,mul_max_of_nonneg _ _ sh.le,mul_zero]
      have le : h*f = h*v-min (h*x 0) 0 := by
        unfold f;rw [mul_sub,mul_min_of_nonneg _ _ sh.le,mul_zero]
      rw [ge] at wl;rw [le] at wh
      obtain ⟨c,bc,cl,ch⟩ := widen (mul_le_mul_of_nonneg_left lo sh.le) small wl wh
      refine ⟨Fin.cons c w,?_,?_⟩
      · intro i;induction i using Fin.cases with
        | zero => exact bc
        | succ i => exact wb _
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
      simp only [Pi.smul_apply,smul_eq_mul,q] at cl ch
      constructor <;> linarith only [cl,ch]
    next =>
      intro t a b
      simp only [mul_one,mul_zero] at a b
      omega

end
end BD.Optim
