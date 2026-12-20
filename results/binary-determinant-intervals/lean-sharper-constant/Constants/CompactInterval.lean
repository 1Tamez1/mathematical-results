import Constants.Alternating
import Constants.Savings
import Constants.Banks

/-! Compact mixed-radix construction. A block can use any positive
number of the available stages, or all of them. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n k D H : ℕ} {X Y Z : Type} {q : Fin n → ℕ}

lemma reduce_neg (A : Matrix X X ℤ) (R : Matrix (Fin (n+1)) X ℤ) (q : Fin n → ℕ) :
    fromBlocks A 0 R (1+subdiag n) + shift q (liftInput X n) (liftOutput X n) =
    fromBlocks A 0 R (bidiag q) := by
  ext (i|i) (j|j)
  · simp [shift,liftInput,liftOutput]
  · simp [shift,liftInput,liftOutput]
  · simp [shift,liftInput,liftOutput]
  change ((1+subdiag n) i j + carry q i j) = bidiag q i j
  induction i using Fin.cases with
  | zero => simp [subdiag,first,bidiag]
  | succ i =>
    simp only [subdiag,bidiag,add_apply,later]
    split <;> simp; ring

theorem construct [Fintype X] [DecidableEq X] (q : Fin n → ℕ)
    (bound : ∀ i, q i ≤ H) (bank : RangeAt X (-(H:ℤ)) H)
    (hd : D < (H+1)*product q) :
    ∃ (M : Matrix (X ⊕ Fin (n+1)) (X ⊕ Fin (n+1)) ℤ) (a : X), Binary M ∧
      Drives (M + shift q (liftInput X n) (liftOutput X n))
        (Sum.inl a) (Sum.inr (Fin.last n)) D := by
  obtain ⟨A,u,a,bin,det,act,c⟩ := bank
  obtain ⟨x,d,z,v,h,r⟩ := alternating q bound hd (e:=1) abs_one
  have pickers (i : Fin (n+1)) : Presentation.DetRange.Covers u (-d i) := by
    have := abs_le.mp (h i)
    exact c _ (by omega) (by omega)
  choose rows bits val using pickers
  let R : Matrix (Fin (n+1)) X ℤ := of rows
  refine ⟨fromBlocks A 0 R (1+subdiag n),a,binary_blocks bin binary_zero bits (sub_bits n),?_⟩
  rw [reduce_neg]
  refine ⟨?_,Sum.elim u x,?_,v.trans (one_mul _)⟩
  · rw [det_fromBlocks_zero₁₂,det,bidiag_det,one_mul]
  rw [blocks_action,act,zero_mulVec,add_zero,bidiag_run q x d z r,pick_left]
  have zero : R *ᵥ u + d = 0 := by
    ext i
    change (∑ j, rows i j * u j) + d i = 0
    rw [val,neg_add_cancel]
  rw [zero]

lemma fib_bank (k : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X = k+1 ∧
      RangeAt X (-(Nat.fib k:ℤ)) (Nat.fib k) := by
  obtain ⟨X,f,d,sz,r⟩ := fibonacci_range k
  have cmp : Nat.fib k ≤ Nat.fib (k+1) := Nat.fib_le_fib_succ
  refine ⟨X,f,d,sz,?_⟩
  rcases r with ⟨A,x,b,bin,t,s,c⟩|⟨A,x,b,bin,t,s,c⟩ <;>
    exact ⟨A,x,b,bin,t,s,fun i l h => c i (by omega) (by omega)⟩

theorem generate [Fintype Y] [Fintype Z] (F : Reverse q Y Z)
    (bound : ∀ i, q i ≤ Nat.fib k) (hd : D < (Nat.fib k+1)*product q) :
    Realized (Fintype.card Z+Fintype.card Y+(k+1)+(n+1)) D := by
  obtain ⟨X,f,h,size,B⟩ := fib_bank k
  obtain ⟨M,a,bin,d⟩ := construct q bound B hd
  obtain ⟨U,ok⟩ := F.encode _ _ bin d
  refine ⟨_,inferInstance,inferInstance,?_,U,_,_,ok,replace_binary ok,replace_value ok⟩
  simp [size,add_assoc]

def Kit (k c t : ℕ) :=
  ∃ (I Y Z : Type) (_ : Fintype I) (_ : Fintype Y) (_ : Fintype Z) (q : I → ℕ),
    Nonempty (Reverse q Y Z) ∧ Fintype.card I + Fintype.card Y + Fintype.card Z = c ∧
    (∏ i, (q i+1)) = t ∧ ∀ i, q i ≤ Nat.fib k

variable {b c t u m : ℕ}

lemma Kit.join (a : Kit k c t) (h : Kit k b u) : Kit k (c+b) (t*u) := by
  obtain ⟨I,X,Z,_,_,_,q,⟨F⟩,fc,ft,fk⟩ := a
  obtain ⟨J,Y,W,_,_,_,r,⟨G⟩,gc,gu,gk⟩ := h
  refine ⟨I ⊕ J,X ⊕ Y,Z ⊕ W,inferInstance,inferInstance,inferInstance,Sum.elim q r,
    ⟨F.append G⟩,?_,?_,?_⟩
  · simp only [Fintype.card_sum]; omega
  · simp [Fintype.prod_sum_type,ft,gu]
  rintro (i|j)
  · exact fk i
  exact gk j

lemma vacant (k : ℕ) : Kit k 0 1 := by
  refine ⟨Empty,Empty,Empty,inferInstance,inferInstance,inferInstance,fun _ => 1,
    ⟨⟨0,0,0,0,binary_zero,binary_zero,binary_zero,binary_zero,fun i => nomatch i⟩⟩,?_⟩
  simp

lemma use_rows {q r : ℕ} (o : Order (4*q)) (p : 0 < q) (h : q ≤ Nat.fib k)
    (part : r ≤ 4*q-2) : Kit k (4*q+r) ((q+1)^r) := by
  obtain ⟨X,f,sz,⟨H⟩⟩ := o
  obtain ⟨F⟩ := cheap (oriented H) sz p (normalized H)
  let e : Fin r ↪ Fin (4*q-2) := Fin.castLEEmb part
  refine ⟨Fin r,{i // i ≠ (oriented H).zero},Unit,inferInstance,inferInstance,inferInstance,
    fun _ => q,⟨F.take e⟩,?_,?_,fun _ => h⟩
  · rw [Fintype.card_subtype_compl (fun i => i = (oriented H).zero),Fintype.card_subtype_eq,
      Fintype.card_fin,Fintype.card_unit,sz]
    omega
  simp

theorem Kit.realize (a : Kit k c t) (lt : D < (Nat.fib k+1)*t) :
    Realized (c+k+2) D := by
  obtain ⟨I,X,Z,_,_,_,q,⟨F⟩,fc,ft,fk⟩ := a
  let e := (Fintype.equivFin I).symm
  have prod : D < (Nat.fib k+1)*product (q ∘ e) := by
    change D < (Nat.fib k+1)*∏ i, (q (e i)+1)
    rw [e.prod_comp (fun i => q i+1),ft]
    exact lt
  have h := generate (k:=k) (F.take e.toEmbedding) (fun i => fk _) prod
  exact (show Fintype.card Z + Fintype.card X + (k+1) + (Fintype.card I+1)
    = c+k+2 by omega) ▸ h

def size (L : List (ℕ × ℕ)) := (L.map fun d => 4*d.1+d.2).sum
def volumeAt (L : List (ℕ × ℕ)) := (L.map fun d => (d.1+1)^d.2).prod

def Fits (k : ℕ) (d : ℕ × ℕ) :=
  Order (4*d.1) ∧ 0 < d.1 ∧ d.1 ≤ Nat.fib k ∧ d.2 ≤ 4*d.1-2

theorem kit (L : List (ℕ × ℕ)) (valid : ∀ d ∈ L, Fits k d) :
    Kit k (size L) (volumeAt L) := by
  induction L with
  | nil => exact vacant k
  | cons d L h =>
    obtain ⟨o,p,r,v⟩ := valid d (by simp)
    exact (use_rows o p r v).join (h (fun j hj => valid j (by simp [hj])))

theorem improved_interval (L : List (ℕ × ℕ)) (valid : ∀ d ∈ L, Fits k d)
    (budget : size L+k+2 ≤ m) (target : D < (Nat.fib k+1)*volumeAt L) : Realized m D :=
  ((kit L valid).realize target).pad budget

end
end BD.Optim.Radix
