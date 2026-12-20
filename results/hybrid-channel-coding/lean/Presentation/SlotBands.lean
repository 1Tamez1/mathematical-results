import Presentation.SlotJump

/-! The narrow interval has zero width for a surviving channel and
allows a constant number of coarse bins of motion for an erased one. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def allowance (n B : ℕ) (σ : ℝ) (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :=
  if l ∈ erased n k h x then 3 * amplitude k B σ else 0

def loSignal (n B : ℕ) (σ : ℝ) (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :=
  center n B σ h l x - allowance n B σ h l x

def hiSignal (n B : ℕ) (σ : ℝ) (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :=
  center n B σ h l x + allowance n B σ h l x

variable (b : Budget n k B S σ L)
variable {x y : Vector (k+m)} {h : Bank S (k+m)}

include b

lemma Budget.nonneg : 0 ≤ L := by
  have := amplitude_pos k B b.scale
  exact le_trans (by positivity) b.speed

lemma Budget.allowance (h : Bank S (k+m)) (l : Fin k) (x : Vector (k+m)) :
    0 ≤ Mesh.allowance n B σ h l x ∧
    Mesh.allowance n B σ h l x ≤ 3 * amplitude k B σ := by
  have := amplitude_pos k B b.scale
  unfold Mesh.allowance
  split <;> constructor <;> first | exact le_rfl | positivity

lemma Budget.cost (v : 0 ≤ t) :
    amplitude k B σ * (n*t) + 3 * amplitude k B σ * ((k*S:ℕ) * (n*t)) ≤ L*t := by
  have u : (1:ℝ) ≤ (k*S:ℕ) := by exact_mod_cast Nat.mul_pos b.channels b.banks
  have := amplitude_pos k B b.scale
  have z := le_mul_of_one_le_right (by positivity : 0 ≤ amplitude k B σ * (n*t)) u
  linarith [mul_le_mul_of_nonneg_right b.speed v]

lemma Budget.fit (v : Cube x) (w : Cube y) (a : 0 ≤ t) (u : Within t x y) :
    loSignal n B σ h l x ≤ hiSignal n B σ h l y + L*t := by
  have p := amplitude_pos k B b.scale
  have t₁ := (b.allowance h l x).1
  have t₂ := (b.allowance h l y).1
  have q := b.cost a
  have z := center_diff n B h l b.scale v u
  have c : 0 ≤ 3 * amplitude k B σ * ((k*S:ℕ) * (n*t)) := by positivity
  unfold loSignal hiSignal
  rcases le_or_gt 1 (((k*S:ℕ):ℝ)*(n*t)) with d|d
  · linarith [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 3*amplitude k B σ)]
  by_cases e : l ∈ erased n k h x
  · rw [Mesh.allowance,if_pos e]
    linarith
  by_cases f : l ∈ erased n k h y
  · rw [Mesh.allowance,Mesh.allowance,if_pos f,if_neg e]
    linarith
  have g : center n B σ h l x = center n B σ h l y := by
    unfold center target
    rw [stage_same v w u e f d]
  linarith [mul_nonneg b.nonneg a]

lemma Budget.band (h : Bank S (k+m)) (l : Fin k) :
    Band L (loSignal n B σ h l) (hiSignal n B σ h l) := by
  have p := amplitude_pos k B b.scale
  refine ⟨b.nonneg,?_,?_,fun v w a u => b.fit v w a u⟩
  · intro x v
    have d : (coarse n x (l.castAdd m):ℝ) ≤ n := by exact_mod_cast coarse_bound n v _
    exact (sub_le_self _ (b.allowance h l x).1).trans
      ((center_range _ _ _ _ _ b.scale).2.trans
        ((mul_le_mul_of_nonneg_left (add_le_add d le_rfl) p.le).trans b.span))
  intro x _
  exact add_nonneg (by unfold center; have := b.scale; positivity) (b.allowance h l x).1

end
end Presentation.Mesh
