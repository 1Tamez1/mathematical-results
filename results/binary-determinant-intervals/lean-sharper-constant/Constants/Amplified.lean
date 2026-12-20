import Constants.Direction

/-! A signed test row that uses the opposite ends of the CRT bank.
No residual height in that bank is required. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
open Discrepancy
variable {s : X} {D W H L G : ℕ}

def Ample (D m : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ) (i : Y) (r : Y → ℤ),
    Fintype.card Y ≤ m ∧ Binary B ∧ PrimitiveAt B i ∧ (∀ j, |r j| ≤ 1) ∧
    (D:ℤ) ≤ |(B.updateRow i r).det|

lemma Ample.pad (a : Ample D n) (h : n ≤ m) : Ample D m := by
  obtain ⟨Y,f,d,B,i,r,u,t⟩ := a
  exact ⟨Y,f,d,B,i,r,u.trans h,t⟩

lemma Ample.use (large : Ample D m) (bound : M n ≤ W*D) (cost : Modest m H)
    (spare : H+W ≤ G+1) (bank : Codec G L) : BD.Optim.Covers n (m+2+2*L) := by
  obtain ⟨Y,fi,de,B,i,r,sz,b,pr,br,dt⟩ := large
  obtain ⟨y,e⟩ := pr
  let U := B.updateRow i y
  have det : U.det=1 := e
  have bits : ∀ l, l≠i → ∀ j, Bit (U l j) := by
    intro l h j;unfold U;rw [updateRow_ne h];exact b _ _
  obtain ⟨z,eq,dir⟩ := powered (s:=i) det br
  have e' : z i = (B.updateRow i r).det := by rw [eq];unfold U;rw [updateRow_idem]
  rw [←e'] at dt
  have cmp : (M n:ℤ) ≤ W*|z i| :=
    (show (M n:ℤ) ≤ W*(D:ℤ) by exact_mod_cast bound).trans
      (mul_le_mul_of_nonneg_left dt (by positivity))
  have pos : 0 < (M n:ℤ) := by exact_mod_cast M_pos n
  have nz : z i ≠ 0 := by intro h;rw [h,abs_zero,mul_zero] at cmp;omega
  have dn : (offset U).det = 1 := by rw [offset,det_fromBlocks_zero₁₂,det,det_one,one_mul]
  obtain ⟨p,hp,pb⟩ := shorten_any nz (W:=W) (d:=1) (by rw [abs_one];omega) dir bits sz cost
  intro d hd
  obtain ⟨q,hq,qb⟩ := shorten_any nz (W:=W) (d:=d)
    (by rw [Int.abs_natCast];omega) dir bits sz cost
  apply packed_drives (final_labels (bit_out bits) bank
    (fun j => (pb j).trans (by omega)) (fun j => (qb j).trans (by omega))) (aug_drives dn hp hq)
  rw [Fintype.card_sum,Fintype.card_unit,two_cost,Fintype.card_sum,Fintype.card_unit];omega

lemma endpoints {Y : Type} [Fintype Y] {x : Y → ℤ}
    (cov : ∀ t : ℤ, |t| ≤ (H:ℤ) → ∃ b : ℤ, Bit b ∧ Presentation.DetRange.Covers x (b-t)) :
    ∃ (u : Y → ℤ) (a : ℤ), (∀ i, |u i| ≤ 1) ∧ |a| ≤ 1 ∧ a-u ⬝ᵥ x=2*(H:ℤ) := by
  obtain ⟨a,ba,y,by',ey⟩ := cov H (by simp)
  obtain ⟨b,bb,z,bz,ez⟩ := cov (-H) (by simp)
  refine ⟨y-z,a-b,?_,?_,?_⟩
  · intro j;rw [Pi.sub_apply,abs_le]
    rcases by' j with v|v <;> rcases bz j with t|t <;> omega
  · rw [abs_le]
    rcases ba with v|v <;> rcases bb with t|t <;> omega
  rw [sub_dotProduct]
  change a-b-((∑ i,y i*x i)-(∑ i,z i*x i))=_
  rw [ey,ez];ring

theorem bank_gain (pr : PrimitiveAt A s) (cap : ∀ i, |A i s| ≤ (H:ℤ))
    (rest : ∀ i j, j ≠ s → Bit (A i j)) (code : Codec H L)
    (big : (D:ℤ) ≤ 2*H*|cof A s s|) :
    Ample D (Fintype.card X+L) := by
  obtain ⟨Y,fi,de,B,x,a,sz,_,bd,det,act,ab,cov⟩ := code
  choose b bb w wb e using fun i => cov _ (cap i)
  let W : Matrix X Y ℤ := of w
  let N := A.updateCol s b
  let T := B⁻¹*feed a s
  let M := fromBlocks B (feed a s) W N
  have reduced : N-W*T = A := by
    ext i l
    by_cases h : l = s
    · subst l
      simp only [sub_apply,N,updateCol_apply,if_true,mul_apply (M:=W),T,
        feed_inverse s det act, W,of_apply,e]
      ring
    simp only [sub_apply,N,updateCol_apply,if_neg h,mul_apply (M:=W),T,
      feed_inverse s det act,mul_zero,sum_const_zero,sub_zero]
  have tr : Transport A M Sum.inr := transport_recover _ _ _ _ det reduced
  obtain ⟨u,t,bu,bt,sign⟩ := endpoints cov
  let v := t • pick s
  refine ⟨Y ⊕ X,inferInstance,inferInstance,M,Sum.inr s,Sum.elim u v,
    by rw [Fintype.card_sum,sz];omega,?_,tr.primitive pr,?_,?_⟩
  · apply binary_blocks bd (feed_bits ab _) wb
    intro i j
    by_cases eq : j=s
    · simp [N,eq,bb]
    simp [N,eq,rest i j eq]
  · rintro (j|j)
    · exact bu _
    by_cases eq : j=s <;> simp [v,pick,eq,bt]
  have split : M.updateRow (Sum.inr s) (Sum.elim u v) =
      fromBlocks B (feed a s) (W.updateRow s u) (N.updateRow s v) := by
    ext (i|i) (j|j) <;> simp [M,updateRow_apply]
  have cut : N.updateRow s v-W.updateRow s u*T = A.updateRow s ((2*(H:ℤ)) • pick s) := by
    ext i j
    by_cases r : i=s
    · subst i;by_cases eq : j=s
      · subst j
        simp [v,T,feed_inverse s det act,pick,mul_apply]
        exact sign
      simp [v,T,feed_inverse s det act,pick,mul_apply,eq]
    have z := congrArg (fun D : Matrix X X ℤ => D i j) reduced
    simpa [sub_apply,updateRow_apply,r,mul_apply] using z
  rw [split,(transport_blocks _ _ _ _ det).det,show B⁻¹*feed a s = T from rfl,cut,
    det_updateRow_smul,abs_mul,abs_of_nonneg (by positivity : 0≤2*(H:ℤ))]
  exact big

end
end BD.Optim
