import Presentation.SlotPacket

/-! Separation of the actual bins for any two sources with common
side information whose transmitted real values are closer than one symbol. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def Similar (σ : ℝ) (x y : Vector k) :=
  ∀ i, x i < y i + σ ∧ y i < x i + σ

variable (b : Budget n k B S σ L)
variable {x y : Vector (k+m)} {h : Bank S (k+m)}

include b

lemma Budget.residues (v : Cube x) (w : Cube y)
    (u : Match n B s k m h x y)
    (e : Similar σ (transmit n B σ L h x) (transmit n B σ L h y))
    (l : Fin k) (p : l ∉ erased n k h x) :
    tailNumber n k (coarse n x) ≡ tailNumber n k (coarse n y) [MOD modulus B l] := by
  have q : l ∉ erased n k h y := u.losses ▸ p
  have t := Nat.le_antisymm (b.near_targets v w p q (e l).1)
    (b.near_targets w v q p (e l).2)
  unfold target stage at t
  rw [u.bits l] at t
  exact symbol_residue t

lemma Budget.tail (v : Cube x) (w : Cube y)
    (u : Match n B s k m h x y)
    (e : Similar σ (transmit n B σ L h x) (transmit n B σ L h y))
    (y' : s ≤ (erased n k h x)ᶜ.card) :
    (fun i : Fin m => coarse n x (Fin.natAdd k i)) =
    (fun i : Fin m => coarse n y (Fin.natAdd k i)) := by
  apply radix_inj (fun _ => coarse_bound n v _) (fun _ => coarse_bound n w _)
  exact survive b.base u.high _ y' (fun l a => b.residues v w u e l (mem_compl.mp a))

lemma Budget.recover (v : Cube x) (w : Cube y)
    (u : Match n B s k m h x y)
    (e : Similar σ (transmit n B σ L h x) (transmit n B σ L h y))
    (y' : s ≤ (erased n k h x)ᶜ.card) :
    coarse n x = coarse n y := by
  funext i
  cases i using Fin.addCases with
  | left l =>
    have := b.near_bins v w (e l).1
    have := b.near_bins w v (e l).2
    have := u.residue l
    omega
  | right l => exact congrFun (b.tail v w u e y') l

end
end Presentation.Mesh
