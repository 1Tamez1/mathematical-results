import Constants.Coding

/-! Reduction to defect one at a cost of the initial deficiency
plus 41 binary orders, from 8192 on. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {B : Matrix Y Y ℤ} {C : Matrix Z Z ℤ} {f : X → Y} {g : Y → Z}

structure Tame (A : Matrix X X ℤ) (n d : ℕ) : Prop where
  low : n ≤ Fintype.card X
  binary : Binary A
  nz : A.det ≠ 0
  dist : Strong A (firstWidth n)
  defic : deficiency A d

def Cheap (a L : ℕ) := a = 1 ∨ Codec ((a+1)/2) L

lemma Cheap.signal {L : ℕ} (u : Cheap a L) (w : Seeds X a)
    (i : X) (h : ¬Bit (signal w i)) : Fits L (signal w i) := by
  rcases u with rfl|u
  · exact (h (signal_bit _ _)).elim
  exact ⟨_,u,digit_limits _⟩

def toll (X : Type) (L : ℕ) : X ⊕ Unit → ℕ := Sum.elim (fun _ => 0) (fun _ => L)

lemma toll_cost (L : ℕ) : budget (toll X L) (toll X L) = 2*L := by
  simp [budget,toll,Fintype.sum_sum_type,two_mul]

lemma cheap_label {L : ℕ} {u v : Seeds X a} {z : ℤ} (b : Binary A)
    (cheap : Cheap a L) (bit : Bit z) :
    Labeled (adjoin A (signal u) (signal v) z) (toll X L) (toll X L) := by
  rintro (i|i) (j|j) ne
  · exact (ne (b _ _)).elim
  · exact Or.inr (cheap.signal v _ ne)
  · exact Or.inl (cheap.signal u _ ne)
  exact (ne bit).elim

theorem shrink {e L : ℕ} (hn : 8192 ≤ n) (hi : 20*Fintype.card X ≤ 21*n)
    (h : Tame A n (d+1)) (le : e+1 ≤ d) (ha : 0 < a) (ht : a ≤ 512)
    (band : Band n a e) (cheap : Cheap a L) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Tame B n d ∧ Fintype.card Y ≤ Fintype.card X + 1 + 2*L ∧ |A.det| ≤ 2*|B.det| := by
  obtain ⟨u,v,choice⟩ := select_border hn h.low hi h.binary h.nz h.dist ha ht band
  obtain ⟨z,bit,t⟩ := choose_corner A (signal u) (signal v)
  obtain ⟨strong,df⟩ := choice z
  obtain ⟨Y,fi,de,B,f,lo,sz,b,tr⟩ := encode (cheap_label (u:=u) (v:=v) h.binary cheap bit)
  rw [← tr.det] at t
  rw [Fintype.card_sum,Fintype.card_unit] at lo sz
  rw [toll_cost] at sz
  refine ⟨Y,fi,de,B,⟨h.low.trans (by omega),b,?_,tr.strong strong,?_⟩,sz,t⟩
  · intro e;rw [e,abs_zero,mul_zero] at t;exact h.nz (abs_nonpos_iff.mp t)
  intro p
  apply (tr.defect p).trans
  have up := h.defic p
  rcases df p with l|l <;> omega

theorem high {t : ℕ} (hn : 8192 ≤ n) (hi : 20*(Fintype.card X+t) ≤ 21*n)
    (h : Tame A n (4+t)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Tame B n 4 ∧ Fintype.card Y ≤ Fintype.card X + t ∧ |A.det| ≤ 2^t*|B.det| := by
  induction t generalizing X with
  | zero => exact ⟨X,inferInstance,inferInstance,A,h,by omega,by simp⟩
  | succ t ih =>
    obtain ⟨Y,fi,de,B,b,c,q⟩ := shrink hn (d:=4+t) (by omega) h (by omega)
      (by decide) (by decide) (band5 hn) (L:=0) (Or.inl rfl)
    obtain ⟨Z,fi',de',C,hC,cC,qC⟩ := ih (by omega) b
    refine ⟨Z,fi',de',C,hC,by omega,q.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left qC (by norm_num)

lemma deficit_bounds (hn : 8192 ≤ n) : 16 ≤ deficit n ∧ 20*(deficit n+41) ≤ n := by
  have cx := (dial_estimates hn).2.2.1
  unfold deficit;omega

theorem reduce (hn : 8192 ≤ n) (h : Tame A n (deficit n)) (hx : Fintype.card X = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Tame B n 1 ∧ Fintype.card Y ≤ n + deficit n + 41 ∧
        |A.det| ≤ 2^(deficit n-1)*|B.det| := by
  have ⟨gd,hd⟩ := deficit_bounds hn
  let t := deficit n - 4
  have gt : 4+t = deficit n := by unfold t;omega
  have h' : Tame A n (4+t) := gt.symm ▸ h
  obtain ⟨X4,fi4,de4,B4,h4,c4,q4⟩ := high hn (by omega) h'
  obtain ⟨X3,fi3,de3,B3,h3,c3,q3⟩ := shrink hn (by omega) (d:=3) h4 (by decide)
    (by decide) (by decide) (band4 hn) (L:=1) (Or.inr codec_one)
  obtain ⟨X2,fi2,de2,B2,h2,c2,q2⟩ := shrink hn (by omega) (d:=2) h3 (by decide)
    (by decide) (by decide) (band3 hn) (L:=5) (Or.inr codec_four)
  obtain ⟨X1,fi1,de1,B1,h1,c1,q1⟩ := shrink hn (by omega) (d:=1) h2 (by decide)
    (by decide) (by decide) (band2 hn) (L:=15) (Or.inr codec_256)
  refine ⟨X1,fi1,de1,B1,h1,by omega,q4.trans ?_⟩
  rw [show deficit n-1=t+3 by omega,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [q3,q2,q1]

end
end BD.Optim
