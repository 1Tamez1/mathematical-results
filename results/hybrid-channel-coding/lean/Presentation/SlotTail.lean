import Presentation.SlotModuli

/-! Pack the coordinates beyond the analog channels into one integer.
Its low part is recovered by the surviving residues, including after
any known additive change to the vector of bins. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

lemma high_low {x y : ℕ} (b : 0 < B) (h : x / B = y / B)
    (u : B ≤ m) (t : x ≡ y [MOD m]) : x = y := by
  have v : x % B + B*(x/B) ≡ y % B + B*(y/B) [MOD m] := by
    rwa [Nat.mod_add_div,Nat.mod_add_div]
  rw [h] at v
  have e := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) v).eq_of_lt_of_lt
    ((Nat.mod_lt x b).trans_le u) ((Nat.mod_lt y b).trans_le u)
  exact (Nat.mod_add_div x B).symm.trans (by rw [h,e,Nat.mod_add_div])

lemma survive {x y : ℕ} (b : 0 < B) (h : x / B^s = y / B^s)
    (V : Finset (Fin k)) (z : s ≤ V.card)
    (v : ∀ l ∈ V, x ≡ y [MOD modulus B l]) : x = y := by
  refine high_low (pow_pos b _) h ?_ (joint_residue V v)
  refine (Nat.pow_le_pow_right b z).trans ?_
  rw [← prod_const]
  exact prod_le_prod' fun l _ => modulus_low B l

def radix (n : ℕ) : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | _+1, q => q 0 + (n+1) * radix n (fun i => q i.succ)

lemma radix_add (n : ℕ) (q e : Fin r → ℕ) :
    radix n (q+e) = radix n q + radix n e := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : radix n (fun i : Fin r => (q+e) i.succ) =
        radix n (fun i => q i.succ) + radix n (fun i => e i.succ) :=
      ih (fun i => q i.succ) (fun i => e i.succ)
    rw [radix,radix,radix,Pi.add_apply,h]
    ring

lemma radix_bound {q : Fin r → ℕ} (h : ∀ i, q i ≤ n) : radix n q < (n+1)^r := by
  induction r with
  | zero => simp [radix]
  | succ r ih =>
    have e := ih (q:=fun i => q i.succ) (fun i => h _)
    rw [radix,pow_succ']
    have u := Nat.mul_le_mul_left (n+1) e
    dsimp at u
    rw [Nat.mul_succ] at u
    have := h 0
    omega

lemma radix_inj {q e : Fin r → ℕ} (h : ∀ i, q i ≤ n) (v : ∀ i, e i ≤ n)
    (t : radix n q = radix n e) : q = e := by
  induction r with
  | zero => exact funext fun i => Fin.elim0 i
  | succ r ih =>
    rw [radix,radix] at t
    have u := congrArg (· % (n+1)) t
    dsimp at u
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h _)),Nat.mod_eq_of_lt (Nat.lt_succ_of_le (v _))] at u
    rw [u] at t
    have y := ih (q:=fun i => q i.succ) (e:=fun i => e i.succ)
      (fun i => h _) (fun i => v _) (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel t))
    funext i
    exact Fin.cases u (fun i => congrFun y i) i

end
end Presentation.Mesh
