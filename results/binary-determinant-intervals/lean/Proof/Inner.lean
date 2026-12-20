import Proof.CoreEncode
import Proof.Hadamard

/-! The integer block to be encoded at one nonempty subset. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s : X} {t d k l L : ℕ}

structure Good (A : Matrix X X ℤ) (s : X) (t : ℕ) (D : ℝ) : Prop where
  bound : ∀ i j, |A i j| ≤ t
  det : A.det = 1
  hole : A s s = 0
  gain : D ≤ |(cof A s s : ℝ)|

def pad (A : Matrix X X ℤ) (Y : Type) [DecidableEq Y] : Matrix (X ⊕ Y) (X ⊕ Y) ℤ :=
  fromBlocks A 0 0 1

lemma Good.pad {D : ℝ} (g : Good A s t D) (pos : 1 ≤ t) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Good (Core.pad A Y) (Sum.inl s) t D := by
  constructor
  · rintro (i|i) (j|j)
    · exact g.bound _ _
    · simp [Core.pad]
    · simp [Core.pad]
    exact (by simpa using digit_bound (binary_one (X:=Y) i j) 0 :
        |(1 : Matrix Y Y ℤ) i j| ≤ 1).trans (by exact_mod_cast pos)
  · rw [Core.pad,det_fromBlocks_zero₂₁,det_one,g.det,mul_one]
  · exact g.hole
  have eq : (Core.pad A Y).updateRow (Sum.inl s) (pick (Sum.inl s)) =
      Core.pad (A.updateRow s (pick s)) Y := by
    ext (i|i) (j|j) <;> simp [Core.pad,pick,Pi.single_apply,updateRow_apply]
  rw [cof,eq,Core.pad,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact g.gain

abbrev Layer (d z : ℕ) := ((Fin d ⊕ Unit) ⊕ Fin 2) ⊕ Fin z

def port (d z : ℕ) : Layer d z := Sum.inl (Sum.inl tip)

lemma layer_card (d z : ℕ) : Fintype.card (Layer d z) = d+3+z := by
  simp [Layer]

lemma packed (h : ∀ i j, |A i j| ≤ t) (ht : 1 ≤ t) (j : X) {u : X ⊕ Unit → ℤ}
    (b : ∀ i, |u i| ≤ (t:ℤ)^2) (e : ((edge A j).updateRow tip u).det = 1) :
    Good (encode (edge A j) tip u t) (Sum.inl tip) t |(A.det:ℝ)| := by
  refine ⟨encode_bound (edge_height h ht j) ht b,by rw [encode_det,e],encode_row _ _ _ _,?_⟩
  rw [encode_cof,cof,←edge_row A j,updateRow_eq_self,edge_det]

theorem trivial_layer (hd : 0 < d) (z : ℕ) (ht : 1 ≤ t) :
    ∃ B : Matrix (Layer d z) (Layer d z) ℤ, Good B (port d z) t 1 := by
  let j : Fin d := ⟨0,hd⟩
  let A : Square d := 1
  have h : ∀ i a, |A i a| ≤ t := fun i a =>
    (by simpa using digit_bound (binary_one (X:=Fin d) i a) 0 : |A i a| ≤ 1).trans
      (by exact_mod_cast ht)
  have b (i : Fin d ⊕ Unit) : |pick tip i| ≤ (t:ℤ)^2 :=
    (by simpa using digit_bound (bit_pick tip i) 0 : |pick tip i| ≤ 1).trans
      (one_le_pow₀ (by exact_mod_cast ht))
  have e : ((edge A j).updateRow tip (pick tip)).det = 1 := by
    rw [←edge_row A j,updateRow_eq_self,edge_det,show A = 1 from rfl,det_one]
  obtain g := (packed h ht j b e).pad ht (Fin z)
  rw [show A.det = 1 from det_one,Int.cast_one,abs_one] at g
  exact ⟨_,g⟩

lemma perfect {H : Square d} (o : Hᵀ * H = (d:ℤ) • (1:Square d)) :
    |(H.det:ℝ)| = signBound d := by
  have det := congrArg Matrix.det o
  rw [det_mul,det_transpose,det_smul,Fintype.card_fin,det_one,mul_one,←sq] at det
  apply (sq_eq_sq₀ (abs_nonneg _) (by unfold signBound; positivity)).mp
  rw [sq_abs,signBound_sq]
  exact_mod_cast det

theorem large_layer (hd : 0 < d) (o : HadamardOrder d) (z : ℕ)
    (fit : d+1 ≤ t) (cap : t ≤ 2^k) (hl : 2 ≤ l)
    (card : (min d k+k)*d+1 ≤ 2^l) (long : 2^Sieve.searchBits l ≤ L) (margin : L ≤ t) :
    ∃ B : Matrix (Layer d z) (Layer d z) ℤ,
      Good B (port d z) t (((t-L:ℕ):ℝ)^d * signBound d) := by
  obtain ⟨H,bit,orth⟩ := o
  let A : Square d := ((t-L:ℕ):ℤ) • H
  have ini : ∀ i j, |A i j| + L ≤ t := by
    intro i j
    rw [show A i j = ((t-L:ℕ):ℤ) * H i j from rfl,abs_mul,Int.abs_natCast]
    rcases bit i j with u|u <;> rw [u] <;> simp <;> omega
  haveI : NeZero d := ⟨hd.ne'⟩
  have dim : Fintype.card (Fin d) ≤ 2^min d k := by
    rw [Fintype.card_fin]
    rcases le_total d k with u|u
    · rw [min_eq_left u]; exact (Nat.lt_two_pow_self (n:=d)).le
    rw [min_eq_right u]; omega
  obtain ⟨B,j,h,v,nz,co⟩ := adjusted A ini cap dim hl (by simpa using card) long
  obtain ⟨u,b,e⟩ := complete_small h (by simpa using fit) nz co
  have ht : 1 ≤ t := by omega
  have g := (packed h ht j b e).pad ht (Fin z)
  refine ⟨_,g.bound,g.det,g.hole,le_trans ?_ g.gain⟩
  have q : |(A.det:ℝ)| ≤ |(B.det:ℝ)| := by exact_mod_cast v
  apply le_trans _ q
  unfold A
  rw [det_smul,Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,
    abs_pow,abs_of_nonneg (Nat.cast_nonneg _),perfect orth]

end
end BD.Core
