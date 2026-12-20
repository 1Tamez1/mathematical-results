import Proof.CoreBorder

/-! Two extra coordinates absorb the completing row of height t².
The distinguished diagonal entry is zero. Its cofactor is preserved. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {A : Matrix X X ℤ} {s : X} {t : ℕ}

def taps (s : X) (t : ℕ) : Matrix X (Fin 2) ℤ :=
  of (fun i j => if i = s then if j = 0 then -1 else -(t:ℤ) else 0)

def parts (u : X → ℤ) (t : ℕ) : Matrix (Fin 2) X ℤ :=
  of (fun i j => if i = 0 then u j % t else u j / t)

def encode (A : Matrix X X ℤ) (s : X) (u : X → ℤ) (t : ℕ) : Matrix (X ⊕ Fin 2) (X ⊕ Fin 2) ℤ :=
  fromBlocks (A.updateRow s 0) (taps s t) (parts u t) 1

lemma encode_row (A : Matrix X X ℤ) (s : X) (u : X → ℤ) (t : ℕ) :
    encode A s u t (Sum.inl s) (Sum.inl s) = 0 := by simp [encode]

lemma encoding (A : Matrix X X ℤ) (s : X) (u : X → ℤ) (t : ℕ) :
    A.updateRow s 0 - taps s t * parts u t = A.updateRow s u := by
  ext i j
  by_cases e : i = s
  · subst i
    simp [mul_apply,Fin.sum_univ_two,taps,parts]
    linarith only [Int.mul_ediv_add_emod (u j) t]
  simp [mul_apply,taps,e]

omit [DecidableEq X] in
lemma parts_bound (ht : 1 ≤ t) {u : X → ℤ} (b : ∀ i, |u i| ≤ (t:ℤ)^2) (i j) :
    |parts u t i j| ≤ t := by
  have p : 0 < (t:ℤ) := by omega
  have lo := Int.emod_nonneg (u j) p.ne'
  have hi := Int.emod_lt_of_pos (u j) p
  have e := Int.mul_ediv_add_emod (u j) t
  change |if i = 0 then u j % (t:ℤ) else u j / (t:ℤ)| ≤ t
  split
  · rw [abs_of_nonneg lo]; exact hi.le
  obtain ⟨le,ge⟩ := abs_le.mp (b j)
  rw [abs_le]
  constructor
  · by_contra! no
    have d : u j / (t:ℤ) ≤ -(t:ℤ)-1 := by omega
    nlinarith only [le,hi,e,mul_le_mul_of_nonneg_left d p.le]
  by_contra! no
  nlinarith only [ge,lo,e,mul_lt_mul_of_pos_left no p]

lemma encode_bound (h : Limits A s t) (ht : 1 ≤ t) {u : X → ℤ}
    (b : ∀ i, |u i| ≤ (t:ℤ)^2) (i j) :
    |encode A s u t i j| ≤ t := by
  rcases i with i|i <;> rcases j with j|j
  · by_cases eq : i = s
    · subst i; simp [encode]
    rw [encode,fromBlocks_apply₁₁,updateRow_ne eq]
    exact h i eq j
  · simp only [encode,fromBlocks_apply₁₂,taps,of_apply]
    split_ifs <;> simp
    omega
  · exact parts_bound ht b i j
  exact (by simpa using digit_bound (binary_one (X:=Fin 2) i j) 0 :
      |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1).trans (by exact_mod_cast ht)

variable [Fintype X]

lemma encode_det (A : Matrix X X ℤ) (s : X) (u : X → ℤ) (t : ℕ) :
    (encode A s u t).det = (A.updateRow s u).det := by
  rw [encode,det_fromBlocks_one₂₂,encoding]

lemma encode_cof (A : Matrix X X ℤ) (s : X) (u : X → ℤ) (t : ℕ) :
    cof (encode A s u t) (Sum.inl s) (Sum.inl s) = cof A s s := by
  have e : (encode A s u t).updateRow (Sum.inl s) (pick (Sum.inl s)) =
      fromBlocks (A.updateRow s (pick s)) 0 (parts u t) 1 := by
    ext (i|i) j
    · by_cases eq : i = s
      · subst i; cases j <;> simp [pick,Pi.single_apply]
      cases j <;> simp [encode,taps,eq]
    cases j <;> simp [encode]
  rw [cof,e,det_fromBlocks_zero₁₂,det_one,mul_one]
  rfl

end
end BD.Core
