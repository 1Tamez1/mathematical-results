import Presentation.DigitBank

/-! Mixed radix expansion, a unit lower bidiagonal system, and the lapse
from a large coefficient to an inner product of binary columns. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {n k D : ℕ} {X Y Z : Type} {q : Fin n → ℕ}

lemma expansion (q : Fin n → ℕ) (pos : ∀ i, 0 < q i) (hd : D < ∏ i, q i) :
    ∃ x d : Fin (n+1) → ℕ, x 0 = 0 ∧ d 0 = 0 ∧ x (Fin.last n) = D ∧
      ∀ i : Fin n, d i.succ < q i ∧ x i.succ = q i*x i.castSucc + d i.succ := by
  induction n generalizing D with
  | zero =>
    have eq : D = 0 := by simpa using hd
    exact ⟨0,0,rfl,rfl,eq.symm,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Fin.prod_univ_castSucc] at hd
    obtain ⟨x,d,z,w,v,r⟩ := ih (fun i => q i.castSucc) (fun i => pos _)
      ((Nat.div_lt_iff_lt_mul (pos (Fin.last n))).mpr hd)
    let snoc (a : Fin (n+1) → ℕ) (b : ℕ) := Fin.snoc (α:=fun _ => ℕ) a b
    have sn (a : Fin (n+1) → ℕ) (b : ℕ) (i : Fin (n+1)) :
        snoc a b i.castSucc = a i := Fin.snoc_castSucc _ _ _
    have endv (a : Fin (n+1) → ℕ) (b : ℕ) :
        snoc a b (Fin.last (n+1)) = b := Fin.snoc_last _ _
    refine ⟨snoc x D,snoc d (D % q (Fin.last n)),(sn _ _ 0).trans z,(sn _ _ 0).trans w,
        endv _ _,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,endv,endv,sn,v]
      exact ⟨Nat.mod_lt D (pos _),(Nat.div_add_mod D _).symm⟩
    | cast i =>
      rw [← Fin.castSucc_succ,sn,sn,sn]
      exact r i

def input (n : ℕ) : Fin (n+1) → Option (Fin n) :=
  Fin.lastCases (motive:=fun _ => Option (Fin n)) none some

def output (n : ℕ) : Fin (n+1) → Option (Fin n) :=
  Fin.cases (motive:=fun _ => Option (Fin n)) none some

def carry (q : Fin n → ℕ) := shift q (input n) (output n)

lemma first (q : Fin n → ℕ) (j : Fin (n+1)) : carry q 0 j = 0 := by
  simp [carry,shift,output]

lemma later (q : Fin n → ℕ) (i : Fin n) (j : Fin (n+1)) :
    carry q i.succ j = if i.castSucc = j then (q i : ℤ) else 0 := by
  induction j using Fin.lastCases with
  | last => simp [carry,shift,output,input]
  | cast j => simp [carry,shift,output,input]

lemma triangular (q : Fin n → ℕ) :
    ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - carry q).det = 1 := by
  have t {i j : Fin (n+1)} (h : i ≤ j) : carry q i j = 0 := by
    induction i using Fin.cases with
    | zero => exact first _ _
    | succ i =>
      rw [later,if_neg]
      intro e
      subst j
      exact (Fin.castSucc_lt_succ i).not_ge h
  have b : (1 - carry q).BlockTriangular OrderDual.toDual := by
    intro i j h
    change i < j at h
    rw [sub_apply,t h.le,one_apply,if_neg h.ne,sub_zero]
  rw [det_of_lowerTriangular _ b]
  exact prod_eq_one (fun i _ => by rw [sub_apply,t le_rfl,one_apply_eq,sub_zero])

lemma run (q : Fin n → ℕ) (x d : Fin (n+1) → ℕ)
    (z : x 0 = 0) (w : d 0 = 0)
    (r : ∀ i : Fin n, x i.succ = q i*x i.castSucc + d i.succ) :
    (1 - carry q) *ᵥ (fun i => (x i : ℤ)) = fun i => (d i : ℤ) := by
  rw [sub_mulVec,one_mulVec]
  ext i
  induction i using Fin.cases with
  | zero => simp [mulVec,dotProduct,first,z,w]
  | succ i => simp [mulVec,dotProduct,later,r i]

def liftInput (X : Type) (n : ℕ) : X ⊕ Fin (n+1) → Option (Fin n) :=
  Sum.elim (fun _ => none) (input n)

def liftOutput (X : Type) (n : ℕ) : X ⊕ Fin (n+1) → Option (Fin n) :=
  Sum.elim (fun _ => none) (output n)

lemma reduce_shift (A : Matrix X X ℤ) (R : Matrix (Fin (n+1)) X ℤ) (q : Fin n → ℕ) :
    fromBlocks A 0 R 1 - shift q (liftInput X n) (liftOutput X n) =
    fromBlocks A 0 R (1 - carry q) := by
  ext (i|i) (j|j)
  · simp [shift,liftInput,liftOutput]
  · simp [shift,liftInput,liftOutput]
  · simp [shift,liftInput,liftOutput]
  rfl

theorem assemble [Fintype X] [DecidableEq X] (q : Fin n → ℕ)
    (pos : ∀ i, 0 < q i) (bound : ∀ i, q i ≤ 2^k)
    (bank : RangeAt X (-(2^k)) (2^k)) (hd : D < ∏ i, q i) :
    ∃ (M : Matrix (X ⊕ Fin (n+1)) (X ⊕ Fin (n+1)) ℤ) (a : X), Binary M ∧
      Drives (M - shift q (liftInput X n) (liftOutput X n))
        (Sum.inl a) (Sum.inr (Fin.last n)) D := by
  obtain ⟨A,u,a,bin,det,act,c⟩ := bank
  obtain ⟨x,d,z,w,v,r⟩ := expansion q pos hd
  have valid (i : Fin (n+1)) : d i ≤ 2^k := by
    induction i using Fin.cases with
    | zero => rw [w]; exact Nat.zero_le _
    | succ i => exact (r i).1.le.trans (bound i)
  have pickers (i : Fin (n+1)) : Covers u (-(d i : ℤ)) := by
    have le : (d i : ℤ) ≤ 2^k := by exact_mod_cast valid i
    exact c _ (neg_le_neg le) (by linarith [Int.natCast_nonneg (d i)])
  choose rows bits val using pickers
  let R : Matrix (Fin (n+1)) X ℤ := of rows
  refine ⟨fromBlocks A 0 R 1,a,binary_blocks bin binary_zero bits binary_one,?_⟩
  rw [reduce_shift]
  refine ⟨?_,Sum.elim u (fun i => (x i : ℤ)),?_,congrArg (fun z : ℕ => (z:ℤ)) v⟩
  · rw [det_fromBlocks_zero₁₂,det,triangular,one_mul]
  rw [blocks_action,act,zero_mulVec,add_zero,run q x d z w (fun i => (r i).2),pick_left]
  have zero : R *ᵥ u + (fun i => (d i : ℤ)) = 0 := by
    ext i
    change (∑ j, rows i j * u j) + d i = 0
    rw [val,neg_add_cancel]
  rw [zero]

def Realized (N D : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X = N ∧
    ∃ (U : Matrix X X ℤ) (a z : X), Witness U a z D ∧
      Binary (U.updateRow a (pick z)) ∧ (U.updateRow a (pick z)).det = (D : ℤ)

theorem interval [Fintype Y] [Fintype Z] (F : Factor q Y Z)
    (pos : ∀ i, 0 < q i) (bound : ∀ i, q i ≤ 2^k) (hd : D < ∏ i, q i) :
    Realized (Fintype.card Z + Fintype.card Y + (2+2*k) + (n+1)) D := by
  obtain ⟨X,f,h,size,B⟩ := bank k
  obtain ⟨M,a,bin,d⟩ := assemble q pos bound B hd
  obtain ⟨U,ok⟩ := F.encode _ _ bin d
  refine ⟨_,inferInstance,inferInstance,?_,U,_,_,ok,replace_binary ok,replace_value ok⟩
  simp [size,add_assoc]

end
end Presentation.DetRange
