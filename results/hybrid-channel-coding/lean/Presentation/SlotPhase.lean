import Presentation.SlotTail

/-! Several choices of timing for a scalar staircase. Points in a
channel's own slot need no precise bin for that channel. Outside it,
different shifted bins have positive separation, even at ties. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def bin (n : ℕ) (x : ℝ) := ⌊n*x⌋₊

def tick (n T : ℕ) (x : ℝ) := ⌊T * (n*x - bin n x)⌋₊

def extra (n T i : ℕ) (x : ℝ) : Fin 2 := if i ≤ tick n T x then 1 else 0

def shifted (n T i : ℕ) (x : ℝ) := bin n x + (extra n T i x).val

lemma bin_le (n : ℕ) {x : ℝ} (h : x ≤ 1) : bin n x ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) h)

lemma bin_start (n : ℕ) {x : ℝ} (h : 0 ≤ x) : (bin n x:ℝ) ≤ n*x :=
  Nat.floor_le (by positivity)

lemma bin_end (n : ℕ) (x : ℝ) : n*x < (bin n x:ℝ)+1 :=
  Nat.lt_floor_add_one _

lemma tick_start (n T : ℕ) {x : ℝ} (h : 0 ≤ x) :
    (tick n T x:ℝ) ≤ T * (n*x - bin n x) :=
  Nat.floor_le (mul_nonneg (by positivity) (sub_nonneg.mpr (bin_start n h)))

lemma tick_end (n T : ℕ) (x : ℝ) :
    T * (n*x - bin n x) < (tick n T x:ℝ)+1 := Nat.lt_floor_add_one _

lemma stable_slot {x : ℝ} (v : i < T) (h : 0 ≤ x) (q : tick n T x ≠ i) :
    (T:ℝ) * (shifted n T i x) + i + 1 ≤ T * (n*x) + T ∧
    T * (n*x) < (T:ℝ) * (shifted n T i x) + i := by
  have b : (i:ℝ)+1 ≤ T := by exact_mod_cast v
  have z : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  rcases lt_or_gt_of_ne q with p|p
  · have a : (tick n T x:ℝ)+1 ≤ i := by exact_mod_cast p
    have e : shifted n T i x = bin n x := by simp [shifted,extra,not_le.mpr p]
    rw [e]
    constructor <;> linarith [tick_end n T x,mul_le_mul_of_nonneg_left (bin_start n h) z.le]
  have a : (i:ℝ)+1 ≤ tick n T x := by exact_mod_cast p
  have e : shifted n T i x = bin n x + 1 := by simp [shifted,extra,p.le]
  rw [e,Nat.cast_succ]
  constructor <;> linarith [tick_start n T h,mul_lt_mul_of_pos_left (bin_end n x) z,
    Nat.cast_nonneg (α:=ℝ) i]

lemma stable_diff {x y : ℝ} (v : i < T) (h : 0 ≤ x) (g : 0 ≤ y)
    (u : tick n T x ≠ i) (w : tick n T y ≠ i)
    (d : x ≤ y+t) (e : shifted n T i y < shifted n T i x) :
    1 ≤ (T:ℝ) * (n*t) := by
  have b : (shifted n T i y:ℝ)+1 ≤ shifted n T i x := by exact_mod_cast e
  have p := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) T)
  have a := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (T:ℝ)*n)
  linarith [(stable_slot v h u).1,(stable_slot v g w).2]

end
end Presentation.Mesh
