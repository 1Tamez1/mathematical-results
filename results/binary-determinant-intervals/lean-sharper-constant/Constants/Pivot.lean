import Constants.Compact
import Constants.Game

/-! A translated CRT lift. By spending residual height on a multiple
of one old column, we magnify a different cofactor. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {H L K' D G : ℕ}

lemma slide (A : Matrix X X ℤ) (y : X → ℤ) (i : X) (z : ℤ) :
    cof (BD.start A (col1 (y-translateRow Aᵀ (Pi.single i z)))) (Sum.inr ()) (Sum.inl i) =
      (adjoin A (pick i) y 0).det+z*A.det := by
  let B := adjoin A (pick i) y z
  let j : X ⊕ Unit := Sum.inr ()
  have h : (BD.start A (col1 (y-translateRow Aᵀ (Pi.single i z)))).updateRow j
      (pick (Sum.inl i)) =
      B.updateCol j (fun k => B k j + (-z) • B k (Sum.inl i)) := by
    ext (u|u) (l|l) <;>
      simp [B,adjoin,col1,rim,wide,BD.start,j,pick,translate_entry,Pi.single_apply,sub_eq_add_neg]
  rw [cof,h,det_updateCol_add_smul_self _ (by simp [j]),Flex.big_corner]

theorem slide_frame (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (big : (D:ℤ) ≤ 2^G*|A.det|) (h : Small m H)
    (spare : G = 0 ∧ H ≤ K' ∨ H+2^G ≤ K') (code : Codec K' L)
    (i : X) : Frame D (m+1+L) := by
  rcases spare with ⟨rfl,sm⟩|sm
  · rw [pow_zero,one_mul] at big
    exact one_column size b nz df big h (by
      obtain ⟨Y,f,d,B,x,a,q,p,b,t,v,ba,h⟩ := code
      exact ⟨Y,f,d,B,x,a,q,p,b,t,v,ba,fun i l => h i (by omega)⟩)
  obtain ⟨y,hy⟩ := crt_lift nz
  obtain ⟨x,bx⟩ := short_coset size b nz y h
  let w := y-translateRow Aᵀ x
  obtain ⟨f,_,q⟩ := Flex.free_sign A.det (adjoin A (pick i) w 0).det G 1
  let z := f 0
  have zz : |z| ≤ (2:ℤ)^G := by have := (q 0).1;unfold z;omega
  let v := w-translateRow Aᵀ (Pi.single i z)
  have bv (j) : |v j| ≤ (K':ℤ) := by
    have a : |w j| ≤ (H:ℤ) := bx _
    have c : |translateRow Aᵀ (Pi.single i z) j| ≤ (2:ℤ)^G := by
      simp only [translate_entry,Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
        mem_univ,if_true,transpose_apply]
      rcases b j i with e|e <;> simp [e,zz]
    exact (abs_sub _ _).trans ((add_le_add a c).trans (by exact_mod_cast sm))
  let B := BD.start A (col1 v)
  have pr := start_prim (col1 v) (((hy.shift x).shift (Pi.single i z)).full nz df)
  let j : X ⊕ Unit := Sum.inr ()
  have e : topSet X Unit = univ.erase j := by ext (i|u) <;> simp [j]
  rw [e] at pr
  have dt : (D:ℤ) ≤ |cof B j (Sum.inl i)| := by
    unfold B j v;rw [slide]
    exact big.trans (q 0).2
  have label : Labeled B 0 (toll X L) := by
    rintro (i|u) (l|w) t
    · exact (t (b _ _)).elim
    · exact Or.inr ⟨K',code,bv i⟩
    · exact (t zero_bit).elim
    exact (t (binary_one u w)).elim
  apply pack_frame label (primitive_iff_completion.mp pr) dt
  simp [budget,toll,Fintype.sum_sum_type,size]

theorem leveraged (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (big : (D:ℤ) ≤ 2^G*|A.det|) (h : Small m H)
    (spare : G = 0 ∧ H ≤ K' ∨ H+2^G ≤ K') (code : Codec K' L) :
    Frame D (m+1+L) := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    have ub : deficiency (1 : Matrix Unit Unit ℤ) 1 := by
      intro p;unfold defect;rw [Fintype.card_unit];omega
    have r : A.det = 1 := det_isEmpty
    rw [r,←det_one (n:=Unit)] at big
    exact slide_frame (by simpa using h.1) binary_one (by simp) ub big h spare code ()
  | inr ne => exact slide_frame size b nz df big h spare code (Classical.choice ne)

end
end BD.Optim
