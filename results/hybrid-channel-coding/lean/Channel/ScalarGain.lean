import Channel.ScalarAddress
import Channel.ScalarCone

/-! The scale is large enough for both the range and the modulus.
A changed grid label forces input distance at least the reserved margin
whenever the first point is stable. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d n P : ℕ} {a K t : ℝ} {x y : Vec (d+1)} {ω : ℝ → ℝ}

def gain (n d P : ℕ) (ω : ℝ → ℝ) : ℝ :=
  4*((n:ℝ)+1)^d*((n:ℝ)+1 + 1/ω (margin n P))

lemma width_spec (z : 0 < n) (p : 0 < P) : 0 < margin n P ∧ margin n P ≤ 1 := by
  have v : (1:ℝ) ≤ P := by exact_mod_cast p
  have u : (1:ℝ) ≤ n := by exact_mod_cast z
  have t : Ray.width P ≤ 1 := (div_le_one (by positivity : 0 < 8*(P:ℝ))).mpr (by linarith)
  exact ⟨by unfold margin Ray.width; positivity, (div_le_one (by positivity : (0:ℝ) < n)).mpr
    (t.trans u)⟩

lemma gain_split (n d P : ℕ) (ω : ℝ → ℝ) : gain n d P ω =
    4*((n:ℝ)+1)^(d+1)+4*((n:ℝ)+1)^d / ω (margin n P) := by
  rw [gain,pow_succ]
  ring

lemma gain_base (s : Shape ω) (z : 0 < n) (p : 0 < P) (d : ℕ) :
    4*((n:ℝ)+1)^(d+1) ≤ gain n d P ω := by
  rw [gain_split]
  have u := s.pos (width_spec z p).1 (width_spec z p).2
  exact le_add_of_nonneg_right (by positivity)

lemma gain_pos (s : Shape ω) (z : 0 < n) (p : 0 < P) (d : ℕ) :
    0 < gain n d P ω := lt_of_lt_of_le (by positivity) (gain_base s z p d)

lemma protect (s : Shape ω) (z : 0 < n) (p : 0 < P) (d : ℕ)
    (u : t ∈ Set.Icc (0:ℝ) 1) (w : margin n P ≤ t) :
    4*((n:ℝ)+1)^(d+1)*t + 4*((n:ℝ)+1)^d ≤ gain n d P ω * ω t := by
  obtain ⟨v,e⟩ := width_spec z p
  have b := s.pos v e
  have g : 4*((n:ℝ)+1)^d ≤ 4*((n:ℝ)+1)^d / ω (margin n P) * ω t := by
    conv => lhs; rw [← div_mul_cancel₀ (4*((n:ℝ)+1)^d) b.ne']
    exact mul_le_mul_of_nonneg_left (s.mono ⟨v.le,e⟩ u w) (by positivity)
  rw [gain_split,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (s.lower _ u) (by positivity)) g

lemma level_bounds (s : Shape ω) (z : 0 < n) (p : 0 < P) (h : a < 1) (u : Cube x) :
    0 ≤ level n a x ∧ level n a x ≤ gain n d P ω := by
  have b := (u 0).1
  unfold level
  refine ⟨by positivity,le_trans ?_ (gain_base s z p d)⟩
  have t := mul_le_mul_of_nonneg_left (rank_total n h u) (by positivity : 0 ≤ 2*((n:ℝ)+1))
  rw [pow_succ]
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) (u 0).2,
    show (0:ℝ) ≤ ((n:ℝ)+1)^d*((n:ℝ)+1) by positivity]

lemma level_motion (z : 0 < n) (v : 0 ≤ a) (u : Cube x) (q : 0 ≤ t) (w : Within t x y) :
    level n a x ≤ level n a y + (4*((n:ℝ)+1)^(d+1)*t+4*((n:ℝ)+1)^d) := by
  have h : 0 ≤ (((n:ℝ)+1)^d-1) := sub_nonneg.mpr (one_le_pow₀ (by simp))
  have g : ((n:ℝ)+1) * (1/n) ≤ 2 := by
    rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ)<n)]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast z]
  have b := mul_le_mul_of_nonneg_left (rank_move z v u w)
    (by positivity : 0 ≤ 2*((n:ℝ)+1))
  have c := mul_le_mul_of_nonneg_left g h
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 ≤ ((n:ℝ)+1)^d from sub_nonneg.mp h)
      (by positivity : 0 ≤ (n:ℝ)+1)) q
  unfold level
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left (w 0).1 (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) q]

variable [Nonempty (Fin d)]

def stable (n d P : ℕ) [Nonempty (Fin d)] (a : ℝ) : Set (Vec (d+1)) :=
  {x | Cube x ∧ margin n P < height n a (sub x)}

lemma fits (s : Shape ω) (z : 0 < n) (p : 0 < P) (j : Fin P) :
    Fits ω (stable n d P (phase j))
      (fun x => level n (phase j) x / gain n d P ω) := by
  have f := gain_pos s z p d
  obtain ⟨v,h⟩ := phase_bounds j
  refine ⟨fun _ u => u.1,fun x u => ?_,fun x u y b => ?_⟩
  · have c := level_bounds s z p (h.trans (by norm_num)) u.1
    exact ⟨div_nonneg c.1 f.le,(div_le_one f).mpr c.2⟩
  have D : dist x y ∈ Set.Icc (0:ℝ) 1 := ⟨dist_nonneg,cube_dist u.1 b.1⟩
  have w : Within (dist x y) x y := (within_dist dist_nonneg).mpr le_rfl
  rw [div_le_iff₀ f,add_mul,div_mul_cancel₀ _ f.ne',mul_comm (ω _)]
  by_cases e : label n (phase j) (sub x) = label n (phase j) (sub y)
  · have H : rank n (phase j) x = rank n (phase j) y :=
      congrArg (radix n) (funext fun i => by simp only [digits_eq,e])
    have l : (n:ℝ) ≤ gain n d P ω := by
      have g : (n:ℝ)+1 ≤ ((n:ℝ)+1)^(d+1) :=
        le_self_pow₀ (by simp) (Nat.succ_ne_zero _)
      linarith [gain_base s z p d]
    rw [level,level,H]
    linarith [mul_le_mul_of_nonneg_left (w 0).1 (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul l (s.lower _ D) dist_nonneg f.le]
  have g : margin n P ≤ dist x y := u.2.le.trans
    (height_across z (show Within (dist x y) (sub x) (sub y) from fun i => w i.succ) e)
  exact (level_motion z v u.1 dist_nonneg w).trans (add_le_add le_rfl (protect s z p d D g))

end
end Channel.Modulus.Seeded
