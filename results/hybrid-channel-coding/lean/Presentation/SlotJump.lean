import Presentation.SlotEnvelope

/-! If two stable symbols differ, the inputs are separated by a
whole slot. All other symbol changes have a controlled additive error. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

lemma stage_same {h : Bank S r} {x y : Vector r} (v : Cube x) (w : Cube y)
    (e : Within t x y) (a : l ∉ erased n k h x) (b : l ∉ erased n k h y)
    (p : ((k*S:ℕ):ℝ) * (n*t) < 1) :
    stage n h l x = stage n h l y := by
  funext i
  have g := assign_lt (h i) l
  have u := safe_tick a i
  have z := safe_tick b i
  apply Nat.le_antisymm
  · exact le_of_not_gt fun q => p.not_ge (stable_diff g (v i).1 (w i).1 u z (e i).1 q)
  exact le_of_not_gt fun q => p.not_ge (stable_diff g (w i).1 (v i).1 z u (e i).2 q)

def amplitude (k B : ℕ) (σ : ℝ) := σ * stride k B

structure Budget (n k B S : ℕ) (σ L : ℝ) : Prop where
  levels : 0 < n
  base : 0 < B
  banks : 0 < S
  channels : 0 < k
  scale : 0 < σ
  span : amplitude k B σ * (n+2:ℝ) ≤ 1
  speed : 4 * amplitude k B σ * n * (k*S:ℕ) ≤ L

lemma amplitude_pos (k B : ℕ) (p : 0 < σ) : 0 < amplitude k B σ :=
  mul_pos p (by exact_mod_cast stride_pos k B)

def center (n B : ℕ) (σ : ℝ) (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :=
  σ * target n B h l x

variable {x y : Vector (k+m)} {h : Bank S (k+m)}

lemma center_range (n B : ℕ) (h : Bank S (k+m)) (l : Fin k)
    (x : Vector (k+m)) (p : 0 < σ) :
    amplitude k B σ * coarse n x (l.castAdd m) ≤ center n B σ h l x ∧
    center n B σ h l x ≤ amplitude k B σ * ((coarse n x (l.castAdd m):ℝ)+2) := by
  obtain ⟨u,v⟩ := target_range n B h l x
  rw [amplitude,center,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast u) p.le,
    mul_le_mul_of_nonneg_left (by exact_mod_cast v) p.le⟩

lemma center_diff (n B : ℕ) (h : Bank S (k+m)) (l : Fin k)
    (p : 0 < σ) (v : Cube x) (e : Within t x y) :
    center n B σ h l x ≤ center n B σ h l y + amplitude k B σ * (n*t+3) := by
  let i := l.castAdd m
  have u : (coarse n x i:ℝ) ≤ (coarse n y i:ℝ) + n*t+1 := by
    unfold coarse
    linarith [bin_start n (v i).1,bin_end n (y i),mul_le_mul_of_nonneg_left
      (e i).1 (Nat.cast_nonneg (α:=ℝ) n)]
  have g := mul_le_mul_of_nonneg_left u (amplitude_pos k B p).le
  unfold i at g
  linarith [(center_range n B h l x p).2,(center_range n B h l y p).1]

end
end Presentation.Mesh
