import Constants.Corner

/-! A pair of height-H banks can encode the common corner at
height 2H². Only one line remains to be encoded after the first
Schur expansion, even for this larger scalar. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {h z d : ℤ} {T H L : ℕ}

lemma centered_division (ph : 0 < h) (lo : 2*h-1 ≤ d) (hi : d ≤ 2*h+1)
    (bound : |z| ≤ 2*h*h) : ∃ c : ℤ, |c| ≤ h ∧ |z-d*c| ≤ h := by
  let c := (z+h)/d
  have p : 0 < d := by omega
  have u : d*c ≤ z+h := by
    have := Int.emod_nonneg (z+h) p.ne'
    have := Int.mul_ediv_add_emod (z+h) d
    unfold c;omega
  have v : z+h < d*(c+1) := by
    have := Int.emod_lt_of_pos (z+h) p
    have e := Int.mul_ediv_add_emod (z+h) d
    unfold c
    rw [mul_add,mul_one];omega
  have b := abs_le.mp bound
  rw [mul_add,mul_one] at v
  have hd := mul_le_mul_of_nonneg_right lo ph.le
  by_cases small : c ≤ h
  · have l : -h ≤ c := by
      by_contra! no
      have := mul_le_mul_of_nonneg_left (show c+1 ≤ -h by omega) p.le
      nlinarith
    exact ⟨c,abs_le.mpr ⟨l,small⟩,by rw [abs_le];omega⟩
  have a := mul_le_mul_of_nonneg_left (show h ≤ c by omega) p.le
  exact ⟨h,by rw [abs_of_pos ph],by rw [abs_le];constructor <;> nlinarith⟩

lemma cross_vector {x : Y → ℤ}
    (cov : ∀ t : ℤ, |t| ≤ h → ∃ b : ℤ, Bit b ∧ Presentation.DetRange.Covers x (b-t))
    (ph : 0 < h) (u : |z| ≤ 2*h*h) :
    ∃ (b : ℤ) (w : Y → ℤ), |b| ≤ h ∧ (∀ j, |w j| ≤ h) ∧ ∑ j, w j*x j = b-z := by
  obtain ⟨a,ba,y,by',ey⟩ := cov (-h) (by rw [abs_neg,abs_of_pos ph])
  obtain ⟨b,bb,v,bv,ev⟩ := cov h (by rw [abs_of_pos ph])
  let d := a-(-h)-(b-h)
  unfold Bit at ba bb
  obtain ⟨c,pc,cc⟩ := centered_division ph (d:=d) (by unfold d;omega) (by unfold d;omega) u
  refine ⟨z-d*c,fun j => -c*(y j-v j),cc,?_,?_⟩
  · intro j
    rcases by' j with e|e <;> rcases bv j with f|f <;> simp [e,f,pc,ph.le]
  simp only [mul_assoc,←mul_sum,sub_mul,sum_sub_distrib,ey,ev]
  unfold d;ring

def Issued (A : Matrix X X ℤ) (L : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ) (f : X → Y),
    Fintype.card X ≤ Fintype.card Y ∧ Fintype.card Y ≤ Fintype.card X + 2*L ∧ Binary B ∧ Transport A B f

lemma issue_simple {A : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ}
    (h : Labeled A (toll X L) (toll X L)) : Issued A L := by
  obtain ⟨Y,fy,dy,B,g,lo,sz,bb,tr⟩ := encode h
  rw [toll_cost] at sz
  exact ⟨Y,fy,dy,B,g,lo,sz,bb,tr⟩


theorem issue_pair {x y : X → ℤ} (b : Binary A) (code : Codec H L) (ph : 0 < H)
    (hx : ∀ i, |x i| ≤ (H:ℤ)) (hy : ∀ i, |y i| ≤ (H:ℤ))
    (hz : |z| ≤ 2*(H:ℤ)*H) : Issued (adjoin A x y z) L := by
  have keep := code
  obtain ⟨Y,fy,dy,D,u,a,sz,pos,bd,det,act,ab,cov⟩ := code
  obtain ⟨v,f,vh,fh,fe⟩ := cross_vector cov (by positivity) hz
  choose t bt w bw eq using fun i => cov _ (hy i)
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
  let r : Y ⊕ X ⊕ Unit → ℕ := Sum.elim (fun _ => 0) (toll X L)
  have pay : budget r 0 = L := by simp [budget,r,toll,Fintype.sum_sum_type]
  have label : Labeled M r 0 := by
    rintro (i|i|i) (l|l|l) ne
    · exact (ne (bd _ _)).elim
    · exact (ne (feed_bits ab j i (Sum.inl l))).elim
    · exact (ne (feed_bits ab j i (Sum.inr l))).elim
    · exact (ne (bw i l)).elim
    · exact (ne (b _ _)).elim
    · exact (ne (bt i)).elim
    · exact Or.inl ⟨_,keep,fh l⟩
    · exact Or.inl ⟨_,keep,hx l⟩
    exact Or.inl ⟨_,keep,vh⟩
  obtain ⟨Z,fz,dz,B,g,lo,sc,bb,tr⟩ := encode label
  rw [Fintype.card_sum] at lo
  rw [pay,Fintype.card_sum,sz] at sc
  exact ⟨Z,fz,dz,B,g ∘ Sum.inr,by omega,by omega,bb,(transport_recover _ _ _ _ det reduced).comp tr⟩


end
end BD.Optim.Flex
