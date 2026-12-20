import Presentation.SlotChance

/-! One residue is transmitted in the low part of each analog symbol.
Here m counts the tail coordinates. The total dimension is k+m. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def tailNumber (n k : ℕ) (q : Fin (k+m) → ℕ) := radix n (fun i : Fin m => q (Fin.natAdd k i))

lemma tail_add (n k : ℕ) (q e : Fin (k+m) → ℕ) :
    tailNumber n k (q+e) = tailNumber n k q + tailNumber n k e :=
  radix_add n (fun i : Fin m => q (Fin.natAdd k i)) (fun i : Fin m => e (Fin.natAdd k i))

lemma coarse_bound (n : ℕ) {x : Vector r} (h : Cube x) (i : Fin r) : coarse n x i ≤ n :=
  bin_le _ (h i).2

lemma tail_bound (n : ℕ) {x : Vector (k+m)} (h : Cube x) :
    tailNumber n k (coarse n x) < (n+1)^m := radix_bound (fun _ => coarse_bound n h _)

def symbol (n B : ℕ) (l : Fin k) (q : Fin (k+m) → ℕ) :=
  stride k B * q (l.castAdd m) + tailNumber n k q % modulus B l

lemma symbol_low (n B : ℕ) (l : Fin k) (q : Fin (k+m) → ℕ) :
    stride k B * q (l.castAdd m) ≤ symbol n B l q := Nat.le_add_right _ _

lemma symbol_high (n B : ℕ) (l : Fin k) (q : Fin (k+m) → ℕ) :
    symbol n B l q < stride k B * (q (l.castAdd m)+1) := by
  rw [symbol,Nat.mul_succ]
  exact Nat.add_lt_add_left ((Nat.mod_lt _ (modulus_pos B l)).trans_le (modulus_high B l)) _

lemma symbol_residue {q e f : Fin (k+m) → ℕ}
    (h : symbol n B l (q+e) = symbol n B l (f+e)) :
    tailNumber n k q ≡ tailNumber n k f [MOD modulus B l] := by
  have t := congrArg (· % stride k B) h
  have b (v : ℕ) := (Nat.mod_lt v (modulus_pos B l)).trans_le (modulus_high B l)
  dsimp [symbol] at t
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (b _),Nat.mod_eq_of_lt (b _),
    tail_add,tail_add] at t
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) t

lemma stage_range (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vector r) (i : Fin r) :
    coarse n x i ≤ stage n h l x i ∧ stage n h l x i ≤ coarse n x i + 1 := by
  have := (change n h l x i).isLt
  simp only [stage,Pi.add_apply]
  omega

def target (n B : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :=
  symbol n B l (stage n h l x)

lemma target_range (n B : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :
    stride k B * coarse n x (l.castAdd m) ≤ target n B h l x ∧
    target n B h l x ≤ stride k B * (coarse n x (l.castAdd m)+2) := by
  have t := stage_range n h l x (l.castAdd m)
  exact ⟨(Nat.mul_le_mul_left _ t.1).trans (symbol_low _ _ _ _),
    (symbol_high n B l (stage n h l x)).le.trans (Nat.mul_le_mul_left _ (by omega))⟩

end
end Presentation.Mesh
