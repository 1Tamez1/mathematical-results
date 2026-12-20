import Proof.Frame
import Proof.Reduction

/-! No frame or probabilistic hypothesis remains in the transfer. The
scale assumptions are only three explicit numerical inequalities. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

variable {n t N : ℕ}

lemma Scale.sq_nat (h : Scale n t) : n*n ≤ 2^t := by
  have v := h.square
  rw [sq] at v
  exact_mod_cast v

lemma Scale.border_room (h : Scale n t) (u : N ≤ 2*n) :
    64*((N+16*t)*N) ≤ 2^(16*t) := by
  have tall := h.tall
  have large := h.large
  have a : (N+16*t)*N ≤ (3*n)*(2*n) := Nat.mul_le_mul (by omega) u
  calc
    _ ≤ 64*((3*n)*(2*n)) := Nat.mul_le_mul_left 64 a
    _ ≤ 2^9*2^t := by nlinarith only [h.sq_nat]
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Scale.bank_room (h : Scale n t) (u : N ≤ 2*n) :
    (2:ℤ)^(30*t) + (N:ℤ) * 2^(16*t) ≤ 2^(40*t) := by
  have tall := h.tall
  have size := h.size
  have a : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  have nn : N ≤ 2^(t+1) := by rw [pow_succ]; have := h.sq_nat; omega
  have lo : N * 2^(16*t) ≤ 2^(30*t) := by
    apply (Nat.mul_le_mul_right _ nn).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2^(30*t)+ N*2^(16*t) ≤ 2^(40*t) := by
    calc
      _ ≤ 2^(30*t)*2 := by omega
      _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast eq

/-- The same deterministic border and rounding argument works after
either independent-entry perturbation or a refresh experiment. -/
theorem finish_transfer_tight {Y : Type} [Fintype Y] [DecidableEq Y] {B : Matrix Y Y ℤ} {D : ℕ}
    (h : Scale n t) (size : Fintype.card Y ≤ n + 8320*t) (bb : Binary B)
    (nB : B.det ≠ 0) (d : deficiency B 4) (dt : (D:ℤ) ≤ 2^(30*t)*|B.det|) :
    Realized (n+9300*t) D := by
  have tall := h.tall
  have large := h.large
  have room : Fintype.card Y + 5 ≤ 2*n := by omega
  have ht : 65536 ≤ (2:ℕ)^(16*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ 16*t by omega)
  obtain ⟨Z,fz,dz,C,s,cz,_,pr,unit,bd,nC,ct,_⟩ :=
    bounded_frame (d:=3) bb nB d ht rfl (h.border_room room)
  let E := botSet Y Z
  have ce : E.card = 5 := (bot_size.trans cz)
  have size' : Fintype.card (Y ⊕ Z) = Fintype.card Y + 5 := by rw [Fintype.card_sum,cz]
  have endpt : (D:ℤ) ≤ 2^(30*t) * |(C.updateRow s (pick s)).det| := by
    rw [← unit,updateRow_eq_self]
    exact dt.trans (mul_le_mul_of_nonneg_left ct (by positivity))
  have nc : (C.updateRow s (pick s)).det ≠ 0 := by
    rw [← unit,updateRow_eq_self]; exact nC
  have reduced := scaled_primitive_interval (s:=s) (j:=s) (A:=C) (D:=D)
    (W:=(2:ℤ)^(30*t)) (B:=(2:ℤ)^(16*t)) (R:=E) (C:=E) (k:=40*t)
    (one_le_pow₀ (by decide)) pr (fun i _ j => bd.bound i j) (by positivity)
    (fun i j _ hi hj => bd.bits i j hi hj) (h.bank_room (by omega)) nc endpt
  rw [ce] at reduced
  exact reduced.pad (by omega)

theorem finish_transfer {Y : Type} [Fintype Y] [DecidableEq Y] {B : Matrix Y Y ℤ} {D : ℕ}
    (h : Scale n t) (size : Fintype.card Y ≤ n + 8320*t) (bb : Binary B)
    (nB : B.det ≠ 0) (d : deficiency B 4) (dt : (D:ℤ) ≤ 2^(30*t)*|B.det|) :
    Realized (n+10000*t) D :=
  (finish_transfer_tight h size bb nB d dt).pad (by omega)

/-- Finite version of the maximum comparison, valid at every scale. -/
theorem finite_transfer [NeZero n] {A : Matrix (Fin n) (Fin n) ℤ} {D : ℕ}
    (h : Scale n t) (b : Binary A) (pos : 0 < vol A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ vol A)
    (target : D ≤ A.det.natAbs) : Realized (n+10000*t) D := by
  obtain ⟨Y,fy,dy,B,size,bb,nB,dt,d⟩ := constant_deficiency h b pos maxi
  have given : (D:ℤ) ≤ |A.det| := by rw [← Int.natCast_natAbs]; exact_mod_cast target
  exact finish_transfer h size bb nB d (given.trans dt)

end
end BD
