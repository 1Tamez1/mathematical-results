import Constants.BoxStep

/-! Composition rules for independently verifiable schedules.
The last two parameters are binary order cost and loss in bits. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

def Reduces (N d r cost loss : ℕ) :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℤ),
    Fintype.card X + cost ≤ N → Binary A → A.det ≠ 0 → deficiency A d →
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Binary B ∧ B.det ≠ 0 ∧ deficiency B r ∧
        Fintype.card Y ≤ Fintype.card X + cost ∧ |A.det| ≤ 2^loss*|B.det|

variable {r g j k : ℕ}

lemma Reduces.self (n d : ℕ) : Reduces n d d 0 0 := by
  intro X fi de A _ b nz df
  exact ⟨X,fi,de,A,b,nz,df,by omega,by simp⟩

lemma Reduces.comp (h : Reduces n d r u v) (q : Reduces n r t j k) :
    Reduces n d t (u+j) (v+k) := by
  intro X fi de A sz b nz df
  obtain ⟨Y,fy,dy,B,by',nb,db,cy,qy⟩ := h X A (by omega) b nz df
  obtain ⟨Z,fz,dz,C,cz,nc,dc,cc,qc⟩ := q Y B (by omega) by' nb db
  refine ⟨Z,fz,dz,C,cz,nc,dc,by omega,qy.trans ?_⟩
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left qc (by positivity)

lemma Reduces.lower (h : Reduces n d r u v) (sm : t ≤ n) : Reduces t d r u v :=
  fun X _ _ A sz => h X A (sz.trans sm)

lemma Reduces.swap (h : Reduces n d r u v) {N c m : ℕ} (size : N ≤ n) (initial : m ≤ d)
    (extra : u ≤ c) (bits : v ≤ k) : Reduces N m r c k := by
  intro X fi de A sz b nz df
  obtain ⟨Y,fy,dy,B,bb,nb,db,cy,qy⟩ := h X A (by omega) b nz (fun p => (df p).trans initial)
  exact ⟨Y,fy,dy,B,bb,nb,db,by omega,qy.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) bits) (abs_nonneg _))⟩

lemma tier (pt : 1 ≤ T) (ok : Allowed n T (e+2) 74)
    (code : Usable T L) (lo : e+1 ≤ r) (j : ℕ) :
    Reduces n (r+j) r (j*(1+2*L)) j := by
  induction j with
  | zero => simpa using Reduces.self n r
  | succ j ih =>
    have step : Reduces n (r+j+1) (r+j) (1+2*L) 1 := by
      intro X fi de A sz b nz df
      obtain ⟨Y,fy,dy,B,bb,nb,db,cy,qy⟩ := box_step b nz df pt ok (by omega) (by omega) code
      exact ⟨Y,fy,dy,B,bb,nb,by simpa using db,by omega,by simpa using qy⟩
    rw [←Nat.add_assoc,Nat.succ_mul,add_comm (j*_)]
    simpa only [add_comm 1 j] using step.comp ih

lemma binary_tier (cap : 50*n ≤ 74*2^(e+2)) (steps : ℕ) :
    Reduces n (e+1+steps) (e+1) steps steps := by
  have ok : Allowed n 2 (e+2) 74 := by
    simpa [Allowed,bill,subtotal,excess,possible] using cap
  simpa using tier (by decide : 1 ≤ 2) ok (L:=0) (Or.inl rfl) le_rfl steps

end
end BD.Optim.Flex
