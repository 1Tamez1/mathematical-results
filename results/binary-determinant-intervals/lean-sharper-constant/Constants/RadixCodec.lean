import Constants.RadixBridge
import Constants.Minimal

/-! A signed Schur bank plus one unit pivot directly supplies
all signed Horner digits. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {k c n m H D : ℕ}

theorem codec_range (code : Codec H k) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X = k+1 ∧
      RangeAt X (-(H:ℤ)) H := by
  obtain ⟨Y,f,d,A,x,a,sz,_,ba,t,e,ab,cov⟩ := code
  let B : Matrix Y Unit ℤ := col1 a
  let y := Sum.elim (fun _ : Unit => (1:ℤ)) (-x)
  have by' : B *ᵥ (fun _ => 1) = a := by ext i;simp [B,mulVec,dotProduct,col1]
  refine ⟨Unit ⊕ Y,inferInstance,inferInstance,by simp [sz,add_comm],
    fromBlocks 1 0 B A,y,Sum.inl (),binary_blocks binary_one binary_zero (fun i j => ab i) ba,
    ?_,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,det_one,t,one_mul]
  · have one : (fun _ : Unit => (1:ℤ)) = pick () := by ext i;simp [pick]
    unfold y;rw [blocks_action,one_mulVec,zero_mulVec,add_zero,by',mulVec_neg,e,add_neg_cancel,
      one,pick_left]
  intro z l h
  obtain ⟨b,tb,w,bw,ew⟩ := cov z (abs_le.mpr ⟨l,h⟩)
  refine ⟨Sum.elim (fun _ => b) w,?_,?_⟩
  · rintro (i|i)
    · exact tb
    exact bw _
  simp [y,Fintype.sum_sum_type,ew]

theorem codec_generate {Y Z : Type} [Fintype Y] [Fintype Z] {q : Fin n → ℕ}
    (F : Reverse q Y Z) (code : Codec H k)
    (bound : ∀ i, q i ≤ H) (hd : D < (H+1)*product q) :
    Realized (Fintype.card Z+Fintype.card Y+(k+1)+(n+1)) D := by
  obtain ⟨X,f,h,size,B⟩ := codec_range code
  obtain ⟨M,a,bin,d⟩ := construct q bound B hd
  obtain ⟨U,ok⟩ := F.encode _ _ bin d
  refine ⟨_,inferInstance,inferInstance,?_,U,_,_,ok,replace_binary ok,replace_value ok⟩
  simp [size,add_assoc]

def Assembly (H c t : ℕ) :=
  ∃ (I Y Z : Type) (_ : Fintype I) (_ : Fintype Y) (_ : Fintype Z) (q : I → ℕ),
    Nonempty (Reverse q Y Z) ∧ Fintype.card I + Fintype.card Y + Fintype.card Z = c ∧
    (∏ i, (q i+1)) = t ∧ ∀ i, q i ≤ H

variable {b c t u m : ℕ}

lemma Assembly.join (a : Assembly H c t) (h : Assembly H b u) : Assembly H (c+b) (t*u) := by
  obtain ⟨I,X,Z,_,_,_,q,⟨F⟩,fc,ft,fk⟩ := a
  obtain ⟨J,Y,W,_,_,_,r,⟨G⟩,gc,gu,gk⟩ := h
  refine ⟨I ⊕ J,X ⊕ Y,Z ⊕ W,inferInstance,inferInstance,inferInstance,Sum.elim q r,
    ⟨F.append G⟩,?_,?_,?_⟩
  · simp only [Fintype.card_sum]; omega
  · simp [Fintype.prod_sum_type,ft,gu]
  rintro (i|j)
  · exact fk i
  exact gk j

lemma blank (H : ℕ) : Assembly H 0 1 := by
  refine ⟨Empty,Empty,Empty,inferInstance,inferInstance,inferInstance,fun _ => 1,
    ⟨⟨0,0,0,0,binary_zero,binary_zero,binary_zero,binary_zero,fun i => nomatch i⟩⟩,?_⟩
  simp

lemma rows_for {q r : ℕ} (o : Order (4*q)) (p : 0 < q) (h : q ≤ H)
    (part : r ≤ 4*q-2) : Assembly H (4*q+r) ((q+1)^r) := by
  obtain ⟨X,f,sz,⟨H⟩⟩ := o
  obtain ⟨F⟩ := cheap (oriented H) sz p (normalized H)
  let e : Fin r ↪ Fin (4*q-2) := Fin.castLEEmb part
  refine ⟨Fin r,{i // i ≠ (oriented H).zero},Unit,inferInstance,inferInstance,inferInstance,
    fun _ => q,⟨F.take e⟩,?_,?_,fun _ => h⟩
  · rw [Fintype.card_subtype_compl (fun i => i = (oriented H).zero),Fintype.card_subtype_eq,
      Fintype.card_fin,Fintype.card_unit,sz]
    omega
  simp

theorem Assembly.realize (a : Assembly H c t) (cd : Codec H k) (lt : D < (H+1)*t) :
    Realized (c+k+2) D := by
  obtain ⟨I,X,Z,_,_,_,q,⟨F⟩,fc,ft,fk⟩ := a
  let e := (Fintype.equivFin I).symm
  have prod : D < (H+1)*product (q ∘ e) := by
    change D < (H+1)*∏ i, (q (e i)+1)
    rw [e.prod_comp (fun i => q i+1),ft]
    exact lt
  have h := codec_generate (F.take e.toEmbedding) cd (fun i => fk _) prod
  exact (show Fintype.card Z + Fintype.card X + (k+1) + (Fintype.card I+1)
    = c+k+2 by omega) ▸ h

def Legal (H : ℕ) (d : ℕ × ℕ) :=
  Order (4*d.1) ∧ 0 < d.1 ∧ d.1 ≤ H ∧ d.2 ≤ 4*d.1-2

theorem bundle (L : List (ℕ × ℕ)) (valid : ∀ d ∈ L, Legal H d) :
    Assembly H (size L) (volumeAt L) := by
  induction L with
  | nil => exact blank H
  | cons d L h =>
    obtain ⟨o,p,r,v⟩ := valid d (by simp)
    exact (rows_for o p r v).join (h (fun j hj => valid j (by simp [hj])))

theorem codec_interval (code : Codec H k) (L : List (ℕ × ℕ)) (valid : ∀ d ∈ L, Legal H d)
    (budget : size L+k+2 ≤ m) (target : D < (H+1)*volumeAt L) : Realized m D :=
  ((bundle L valid).realize code target).pad budget

theorem codec_cover (code : Codec H k) (L : List (ℕ × ℕ)) (valid : ∀ d ∈ L, Legal H d)
    (budget : size L+k+2 ≤ m)
    (test : (n+1)^(n+1) < ((H+1)*volumeAt L)^2 * 2^(2*n)) : Covers n m := by
  intro t ht
  apply codec_interval code L valid budget
  by_contra! h
  exact (not_le_of_gt test) ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (h.trans ht) 2)).trans (normalized_squared _))

end
end BD.Optim.Radix
