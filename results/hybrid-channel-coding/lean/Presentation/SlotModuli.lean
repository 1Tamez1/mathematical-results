import Presentation.BoxLimits
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

/-! A deterministic erasure code with small pairwise coprime moduli.
All evaluations are additive in the unknown integer. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def modulus (B : ℕ) (l : Fin k) := 1 + (B+l.val)*Nat.factorial k

def stride (k B : ℕ) := 1 + (B+k)*Nat.factorial k

lemma stride_pos (k B : ℕ) : 0 < stride k B := by unfold stride; omega

lemma modulus_pos (B : ℕ) (l : Fin k) : 0 < modulus B l := by unfold modulus; omega

lemma modulus_low (B : ℕ) (l : Fin k) : B ≤ modulus B l := by
  have t := Nat.le_mul_of_pos_right (B+l.val) (Nat.factorial_pos k)
  unfold modulus
  omega

lemma modulus_high (B : ℕ) (l : Fin k) : modulus B l ≤ stride k B :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left l.isLt.le _)) _

lemma stride_bound (k : ℕ) (h : 0 < B) :
    stride k B ≤ (1+(1+k)*Nat.factorial k) * B := by
  unfold stride
  have t : k ≤ k*B := Nat.le_mul_of_pos_right _ h
  have u := Nat.mul_le_mul_right (Nat.factorial k) t
  nlinarith

lemma modulus_pair (B : ℕ) (v : l.val < u.val) :
    Nat.Coprime (modulus B l) (modulus B u) := by
  have d : Nat.Coprime (modulus B l) (Nat.factorial k) :=
    ((Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)).symm
  have e := d.of_dvd_right (Nat.dvd_factorial (Nat.sub_pos_of_lt v)
    (show u.val-l.val ≤ k by omega))
  have p : modulus B u = modulus B l + (u.val-l.val)*Nat.factorial k := by
    rw [modulus,modulus,add_assoc 1,← add_mul,show B+l.val+(u.val-l.val) = B+u.val by omega]
  rw [p,Nat.coprime_self_add_right]
  exact e.mul_right d

lemma modulus_distinct (B : ℕ) (v : l ≠ u) :
    Nat.Coprime (modulus B l) (modulus B u) := by
  rcases lt_or_gt_of_ne (show l.val ≠ u.val from mt Fin.ext v) with e|e
  · exact modulus_pair B e
  exact (modulus_pair B e).symm

lemma joint_residue (V : Finset (Fin k)) {x y : ℕ}
    (h : ∀ l ∈ V, x ≡ y [MOD modulus B l]) :
    x ≡ y [MOD ∏ l ∈ V, modulus B l] := by
  induction V using Finset.induction_on with
  | empty => simp [Nat.ModEq]; omega
  | @insert l V p ih =>
    rw [prod_insert p]
    have d : Nat.Coprime (modulus B l) (∏ i ∈ V, modulus B i) :=
      Nat.Coprime.prod_right (fun i t => modulus_distinct B (by rintro rfl; contradiction))
    exact (Nat.modEq_and_modEq_iff_modEq_mul d).mp
      ⟨h l (mem_insert_self _ _),ih (fun i t => h i (mem_insert_of_mem t))⟩

end
end Presentation.Mesh
