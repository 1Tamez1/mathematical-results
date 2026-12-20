import Presentation.SlotLength

/-! A uniform code for every positive noise radius when k ≤ r.
Only the bin residues of the first k coordinates need to be sent. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def period (n : ℕ) (δ : ℝ) := ⌊4 * δ * n⌋₊ + 2
def quant (b q : ℕ) : Fin (b+1) := ⟨q % (b+1),Nat.mod_lt _ (Nat.succ_pos b)⟩

abbrev ShortTag (n k m : ℕ) (δ : ℝ) :=
  (Fin k → Fin (period n δ)) × (Fin m → Fin (n+1))

def flatCount (n k m : ℕ) (δ : ℝ) := (period n δ)^k * (n+1)^m

lemma tag_number (n k m : ℕ) (δ : ℝ) :
    Fintype.card (ShortTag n k m δ) = flatCount n k m δ := by simp [ShortTag,flatCount]

def project (k m : ℕ) (x : Vector (k+m)) : Vector k := fun i => x (i.castAdd m)

def simpleTag (n k m : ℕ) (δ : ℝ) (x : Vector (k+m)) : ShortTag n k m δ :=
  (fun i => quant (⌊4 * δ * n⌋₊ + 1) (coarse n x (i.castAdd m)),
   fun i => quant n (coarse n x (Fin.natAdd k i)))

lemma period_upper (n : ℕ) (u : 0 ≤ δ) : (period n δ:ℝ) ≤ 4 * δ * n + 2 := by
  rw [period,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

lemma bin_difference {x y : ℝ} (n : ℕ) (u : 0 ≤ x) (t : x < y + 4*δ) :
    bin n x < bin n y + period n δ := by
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_add,period,Nat.cast_add,Nat.cast_ofNat]
  linarith [bin_start n u,bin_end n y,Nat.lt_floor_add_one (4*δ*n),
    mul_le_mul_of_nonneg_left t.le (Nat.cast_nonneg (α:=ℝ) n)]

lemma mod_close {x y : ℕ} (a : x % B = y % B) (v : x < y+B) (w : y < x+B) :
    x = y := by
  rcases lt_trichotomy x y with t|t|t
  · have h := (Nat.modEq_iff_dvd' t.le).mp (show x ≡ y [MOD B] from a)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt t) h
    omega
  · exact t
  have h := (Nat.modEq_iff_dvd' t.le).mp (show y ≡ x [MOD B] from a.symm)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt t) h
  omega

lemma simple_match {x y : Vector (k+m)} (v : Cube x) (w : Cube y)
    (t : simpleTag n k m δ x = simpleTag n k m δ y)
    (q : Similar (4*δ) (project k m x) (project k m y)) : coarse n x = coarse n y := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have e : coarse n x (i.castAdd m) % period n δ = coarse n y (i.castAdd m) % period n δ :=
      congrArg (fun z => (z.1 i).val) t
    exact mod_close e (bin_difference n (v _).1 (q i).1) (bin_difference n (w _).1 (q i).2)
  | right i =>
    have e : coarse n x (Fin.natAdd k i) % (n+1) = coarse n y (Fin.natAdd k i) % (n+1) :=
      congrArg (fun z => (z.2 i).val) t
    rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (coarse_bound n v _)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (coarse_bound n w _))] at e

end
end Presentation.Mesh
