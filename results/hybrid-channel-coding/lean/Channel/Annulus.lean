import Channel.Diamond

/-! A polygonal annulus. Each output is sensitive by at most 2 to its
angle and 1/4 to its radius, so iterating the map costs bounded speed. -/
namespace Channel.Roll
open Fold
noncomputable section

def coord (x z : ℝ) : ℝ := 1/2+(1+z)*arm x

variable {x y t z w : ℝ}

lemma coord_range (x : ℝ) (u : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ coord x z ∧ coord x z ≤ 1 := by
  obtain ⟨a,b⟩ := u
  obtain ⟨g,f⟩ := abs_le.mp (arm_bound x)
  rw [coord]
  constructor <;> nlinarith

lemma coord_lip (u : 0 ≤ z ∧ z ≤ 1) (v : |x-y| ≤ t) (b : |z-w| ≤ 3*t) :
    |coord x z - coord y w| ≤ 3*t := by
  have p := (abs_nonneg _).trans v
  obtain ⟨g,h⟩ := wave_abs v
  have a : |arm x-arm y| ≤ t := by
    rw [arm,arm,abs_le]
    constructor <;> linarith
  have c : |1+z| ≤ 2 := abs_le.mpr ⟨by linarith [u.1],by linarith [u.2]⟩
  rw [show coord x z - coord y w = (1+z)*(arm x-arm y) + (z-w)*arm y by
    rw [coord,coord]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul c a (abs_nonneg _) (by norm_num))
    (mul_le_mul b (arm_bound _) (abs_nonneg _) (by positivity))).trans (by linarith)

lemma radius (x : ℝ) (u : 0 ≤ z) :
    |coord x z-1/2| + |coord (x+1/4) z-1/2| = (1+z)*(1/4) := by
  simp only [coord,add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0 ≤ 1+z by linarith),
    ← mul_add,sum_arm]

lemma radius_gap (u : 0 ≤ z) (v : 0 ≤ w)
    (a : |coord x z - coord y w| ≤ t)
    (b : |coord (x+1/4) z - coord (y+1/4) w| ≤ t) :
    |z-w| ≤ 8*t := by
  have d {A B : ℝ} (e : |A-B| ≤ t) : abs (|A-1/2| - |B-1/2|) ≤ t :=
    (abs_abs_sub_abs_le _ _).trans (by rwa [sub_sub_sub_cancel_right])
  obtain ⟨f,g⟩ := abs_le.mp (d a)
  obtain ⟨i,j⟩ := abs_le.mp (d b)
  rw [abs_le]
  constructor <;> linarith [radius x u,radius y v]

lemma arm_gap (u : 0 ≤ z) (b : |z-w| ≤ 8*t) (a : |coord x z - coord y w| ≤ t) :
    |arm x-arm y| ≤ 3*t := by
  have p := (abs_nonneg _).trans a
  calc
    _ ≤ |1+z| * |arm x-arm y| :=
      le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
    _ = |coord x z - coord y w + (w-z)*arm y| := by
      rw [← abs_mul,coord,coord]; congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_sub_comm w z]
      exact (add_le_add a (mul_le_mul b (arm_bound _) (abs_nonneg _)
        (by positivity))).trans (by linarith)

lemma Arc.weaken {s : ℝ} (d : Arc s x y) (a : s ≤ t) : Arc t x y := by
  obtain ⟨j,h⟩ := d
  exact ⟨j,h.trans a⟩

theorem inverse (u : 0 ≤ z) (v : 0 ≤ w)
    (a : |coord x z - coord y w| ≤ t)
    (b : |coord (x+1/4) z - coord (y+1/4) w| ≤ t) :
    |z-w| ≤ 8*t ∧ Arc (8*t) x y := by
  have h := radius_gap u v a b
  exact ⟨h,(arc (arm_gap u h a) (arm_gap u h b)).weaken (by linarith [abs_nonneg (coord x z-coord y w)])⟩

end
end Channel.Roll
