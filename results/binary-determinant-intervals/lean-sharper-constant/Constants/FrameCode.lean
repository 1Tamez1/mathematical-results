import Constants.Frame
import Proof.Rounding

/-! Turning the primitive core into a completely binary rectangular frame. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {B : Matrix Y Y ℤ} {C : Matrix Z Z ℤ} {f : X → Y} {g : Y → Z}

def Frame (D m : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ) (i j : Y),
    Fintype.card Y ≤ m ∧ Binary B ∧ PrimitiveAt B i ∧ (D:ℤ) ≤ |cof B i j|

lemma Frame.pad {D : ℕ} (h : Frame D n) (le : n ≤ m) : Frame D m := by
  obtain ⟨Y,fi,de,B,i,j,sz,t⟩ := h
  exact ⟨Y,fi,de,B,i,j,sz.trans le,t⟩

lemma pack_frame {r c : X → ℕ} {D : ℕ} {i j : X} (h : Labeled A r c)
    (pr : PrimitiveAt A i) (dt : (D:ℤ) ≤ |cof A i j|) (sz : Fintype.card X + budget r c ≤ m) :
    Frame D m := by
  obtain ⟨Y,fi,de,B,f,_,bound,b,tr⟩ := encode h
  exact ⟨Y,fi,de,B,f i,f j,bound.trans sz,b,tr.primitive pr,by rw [tr.cofactor];exact dt⟩

def rowFee (X : Type) (L : ℕ) : X ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 0) (fun i => if i then L else 0)

def colFee (X : Type) : X ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 11)

lemma fee_total (L : ℕ) :
    budget (rowFee X L) (colFee X) = L + 22 := by
  simp [budget,rowFee,colFee,Fintype.sum_sum_type]

lemma codec_40 : Codec 40 11 := fib_codec (n:=10) (by decide)

lemma frame_labels {T L : ℕ} (c : Codec T L) (h : 4 ≤ T)
    (b : Binary A) {C : Matrix X Bool ℤ} {x : X → ℤ} {w : Bool → Fin T}
    (hc : ∀ i j, |C i j| ≤ 40) (hx : ∀ i, |x i| ≤ 4) :
    Labeled ((BD.start A C).updateRow (Sum.inr true) (corners x w)) (rowFee X L) (colFee X) := by
  haveI : NeZero T := ⟨by omega⟩
  have t : (4:ℤ) ≤ T := by exact_mod_cast h
  intro i j
  rw [updateRow_apply]
  split
  next eq =>
    subst i
    intro _
    apply Or.inl
    refine ⟨T,c,?_⟩
    cases j with
    | inl j => exact (hx j).trans t
    | inr j => exact box_entry_bound w _
  next ne =>
    intro h'
    rcases i with i|i <;> rcases j with j|j
    · exact (h' (b _ _)).elim
    · exact Or.inr ⟨_,codec_40,hc _ _⟩
    · exact (h' zero_bit).elim
    exact (h' (binary_one i j)).elim

theorem finite_frame {T L D : ℕ} (hn : 8192 ≤ n) (h : Tame A n 1)
    (hi : 20*Fintype.card X ≤ 21*n) (hd : (D:ℤ) ≤ |A.det|)
    (ht : 8*(Fintype.card X+2) ≤ T) (c : Codec T L) :
    Frame D (Fintype.card X + 24 + L) := by
  haveI : NeZero T := ⟨by omega⟩
  obtain ⟨C,x,w,hc,hx,pr,dt⟩ := two_scalar_frame hn h hi ht
  apply pack_frame (frame_labels (w:=w) c (by omega) h.binary hc hx) pr (hd.trans dt)
  rw [fee_total,Fintype.card_sum,Fintype.card_bool]
  omega

lemma packed_drives {r c : X → ℕ} {i j : X} (h : Labeled A r c)
    (dv : Drives A i j (d:ℤ)) (sz : Fintype.card X + budget r c ≤ n) : Realized n d := by
  obtain ⟨Y,fi,de,B,f,_,bound,b,tr⟩ := encode h
  have hB := (tr.drives dv).witness b
  exact Realized.pad ⟨Y,fi,de,rfl,B,f i,f j,hB,replace_binary hB,replace_value hB⟩ (bound.trans sz)

lemma completion_data {i j : X} (pr : PrimitiveAt A i) (b : Binary A) :
    ∃ B : Matrix X X ℤ, B.det = 1 ∧ (∀ r, r ≠ i → ∀ l, Bit (B r l)) ∧ B⁻¹ j i = cof A i j := by
  obtain ⟨w,det⟩ := pr
  let M := A.updateRow i w
  have dm : M.det = 1 := det
  have un : IsUnit M.det := by rw [dm]; exact isUnit_one
  have inv : pick j = ∑ r, (M⁻¹) j r • M r := by
    ext l
    have v := congrArg (fun N : Matrix X X ℤ => N j l) (M.nonsing_inv_mul un)
    simpa [mul_apply,pick,Pi.single_apply,eq_comm] using v.symm
  refine ⟨M,dm,?_,?_⟩
  · intro r hr l
    unfold M;rw [updateRow_ne hr]; exact b _ _
  rw [cof,← updateRow_idem A i w (pick j)]
  change M⁻¹ j i = (M.updateRow i (pick j)).det
  rw [inv,det_updateRow_sum,dm,smul_eq_mul,mul_one]

def twoFee (i : X) (L : ℕ) : X ⊕ Unit → ℕ :=
  Sum.elim (fun r => if r = i then L else 0) (fun _ => L)

lemma two_cost (i : X) (L : ℕ) :
    budget (twoFee i L) 0 = 2*L := by
  simp [budget,twoFee,Fintype.sum_sum_type,two_mul]

lemma final_labels {L H : ℕ} {u v : X → ℤ} {i : X}
    (bit : ∀ r, r ≠ i → ∀ l, Bit (A r l)) (bank : Codec H L)
    (hu : ∀ r, |u r| ≤ H) (hv : ∀ r, |v r| ≤ H) :
    Labeled (augmented A i u v) (twoFee i L) 0 := by
  rintro (r|r) (l|l) ne
  · by_cases eq : r = i
    · subst r
      apply Or.inl
      simp only [twoFee,Sum.elim_inl,if_true,augmented,fromBlocks_apply₁₁,updateRow_self]
      exact ⟨_,bank,hu l⟩
    exact (ne (by rw [augmented,fromBlocks_apply₁₁,updateRow_ne eq];exact bit r eq l)).elim
  · exact (ne zero_bit).elim
  · exact Or.inl ⟨_,bank,show |-v l| ≤ H by rw [abs_neg]; exact hv l⟩
  exact (ne (binary_one r l)).elim

def Roundable (m H : ℕ) :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℤ) (i j : X),
    Fintype.card X ≤ m → A.det = 1 → (∀ r, r ≠ i → ∀ l, Bit (A r l)) →
      A⁻¹ j i ≠ 0 → ∀ z : ℤ, |z| ≤ |A⁻¹ j i| →
        ∃ c : X → ℤ, c i = z ∧ ∀ l, |translateRow A c l| ≤ H

theorem centered {H : ℕ} (hm : m+1 ≤ 2*H) : Roundable m H := by
  intro X fi de A i j sz det bits nz z hz
  have limits : Limits A i 1 :=
    fun r hr l => by simpa using digit_bound (bits r hr l) 0
  obtain ⟨c,e,h⟩ := centered_row det limits nz (d:=z) (W:=1) (by rwa [one_mul])
  refine ⟨c,e,fun l => ?_⟩
  have := h l
  simp only [mul_one] at this
  omega

theorem Frame.interval {L H : ℕ} (frame : Frame (M n) m) (round : Roundable m H)
    (bank : Codec H L) : Covers n (m+1+2*L) := by
  obtain ⟨Y,fi,de,B,i,j,sz,b,pr,dt⟩ := frame
  obtain ⟨U,det,bits,e⟩ := completion_data (j:=j) pr b
  rw [←e] at dt
  have pos : 0 < (M n:ℤ) := by exact_mod_cast M_pos n
  have nz : U⁻¹ j i ≠ 0 := abs_pos.mp (pos.trans_le dt)
  have short := round Y U i j sz det bits nz
  obtain ⟨p,hp,pb⟩ := short 1 (by rw [abs_one];omega)
  intro d hd
  obtain ⟨q,hq,qb⟩ := short d (by rw [Int.abs_natCast];omega)
  apply packed_drives (final_labels bits bank pb qb) (aug_drives det hp hq)
  rw [Fintype.card_sum,Fintype.card_unit,two_cost]
  omega

end
end BD.Optim
