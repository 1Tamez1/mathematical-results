import Presentation.SlotBands

/-! The common continuous encoder and its exact values on surviving
channels. All channels determine their coarse coordinate up to a constant. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def transmit (n B : ℕ) (σ L : ℝ) (h : Bank S (k+m)) (x : Vector (k+m)) : Vector k :=
  fun l => envelope L (loSignal n B σ h l) x

variable (b : Budget n k B S σ L)
variable {x y : Vector (k+m)} {h : Bank S (k+m)}

include b

lemma Budget.signal_range (x : Vector (k+m)) : Cube (transmit n B σ L h x) :=
  fun i => (b.band h i).range x

lemma Budget.signal_lip (a : 0 ≤ t) (u : Within t x y) :
    Within (L*t) (transmit n B σ L h x) (transmit n B σ L h y) :=
  fun i => ⟨(b.band h i).lip a u,(b.band h i).lip a u.flip⟩

lemma Budget.stable (v : Cube x) (e : l ∉ erased n k h x) :
    transmit n B σ L h x l = σ * target n B h l x := by
  have t := (b.band h l).select v
  rwa [loSignal,hiSignal,Mesh.allowance,if_neg e,sub_zero,add_zero,center,
    ← le_antisymm_iff,eq_comm] at t

lemma Budget.coarse_range (v : Cube x) (h : Bank S (k+m)) (l : Fin k) :
    amplitude k B σ * coarse n x (l.castAdd m) - 3*amplitude k B σ ≤ transmit n B σ L h x l ∧
    transmit n B σ L h x l ≤ amplitude k B σ * coarse n x (l.castAdd m) + 5*amplitude k B σ := by
  have z := (b.band h l).select v
  have q := (b.allowance h l x).2
  obtain ⟨u,w⟩ := center_range n B h l x b.scale
  unfold transmit
  rw [loSignal,hiSignal] at z
  constructor <;> linarith [z.1,z.2]

lemma Budget.near_bins (v : Cube x) (w : Cube y)
    (e : transmit n B σ L h x l < transmit n B σ L h y l + σ) :
    coarse n x (l.castAdd m) < coarse n y (l.castAdd m) + 9 := by
  have t : σ ≤ amplitude k B σ :=
    le_mul_of_one_le_right b.scale.le (by exact_mod_cast stride_pos k B)
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_add,Nat.cast_ofNat]
  apply lt_of_mul_lt_mul_left _ (amplitude_pos k B b.scale).le
  linarith [(b.coarse_range v h l).1,(b.coarse_range w h l).2]

lemma Budget.near_targets (v : Cube x) (w : Cube y)
    (p : l ∉ erased n k h x) (q : l ∉ erased n k h y)
    (e : transmit n B σ L h x l < transmit n B σ L h y l + σ) :
    target n B h l x ≤ target n B h l y := by
  rw [b.stable v p,b.stable w q] at e
  apply Nat.le_of_lt_succ
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_succ]
  apply lt_of_mul_lt_mul_left _ b.scale.le
  rwa [mul_add,mul_one]

end
end Presentation.Mesh
