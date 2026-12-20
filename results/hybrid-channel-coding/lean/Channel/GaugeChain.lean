import Channel.GaugeConcave

/-! Every admissible signal obeys the envelope by equally spaced
subdivision of a segment. A zero lower slope forces a constant signal. -/
namespace Channel.Modulus.Gauge
open Set Presentation.Mesh
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {a b s t : ℝ} {r M : ℕ} {x y : Vec r} {f : Vec r → Vec 1}

lemma steps (u : Cube x) (v : Cube y) (n : ℕ) (g : 0 < n) :
    ∃ z : ℕ → Vec r, z 0 = x ∧ z n = y ∧ (∀ i ≤ n, Cube (z i)) ∧
      ∀ i, dist (z i) (z (i+1)) = dist x y / n := by
  let z (i : ℕ) := x + ((i:ℝ)/n) • (y-x)
  have w : (0:ℝ) < n := by positivity
  refine ⟨z,by simp [z],by simp [z,div_self w.ne'],?_,?_⟩
  · intro i e j
    have q : x j ∈ Icc (0:ℝ) 1 := u j
    have h : x j + (y j - x j) ∈ Icc (0:ℝ) 1 := by rw [add_sub_cancel]; exact v j
    exact (convex_Icc _ _).add_smul_mem q h
      (show (i:ℝ)/n ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one w).mpr (by exact_mod_cast e)⟩)
  intro i
  have t : (((i+1:ℕ):ℝ)/n - (i:ℝ)/n) = 1/n := by push_cast; ring
  unfold z
  rw [dist_comm,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,t,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm,dist_comm y,one_div,
    inv_mul_eq_div]

lemma chain (w : Gauge ω) (c : Controlled ω f) (u : Cube x) (v : Cube y)
    (e : s ∈ Ioc (0:ℝ) 1) : dist (f x) (f y) ≤ line ω (dist x y) s := by
  let d := dist x y
  let n := ⌊d/s⌋₊+1
  have h := e.1
  have pd : 0 ≤ d := dist_nonneg
  have b : 0 < n := Nat.succ_pos _
  have j : 0 < (n:ℝ) := by positivity
  have a : d / n ≤ s := (div_le_iff₀ j).mpr ((div_le_iff₀' h).mp
    (by simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (d/s)).le))
  have p := w.nonneg ⟨h.le,e.2⟩
  obtain ⟨z,i,k,t,g⟩ := steps u v n b
  have l (m : ℕ) (m1 : m < n) : dist (f (z m)) (f (z (m+1))) ≤ ω s := by
    have q : dist (z m) (z (m+1)) ∈ Icc (0:ℝ) 1 := ⟨dist_nonneg,(g m).le.trans (a.trans e.2)⟩
    exact ((within_dist (w.nonneg q)).mp (c (t m m1.le) (t _ m1))).trans
      (w.mono q ⟨h.le,e.2⟩ ((g m).le.trans a))
  have g₁ := dist_le_range_sum_dist (fun m => f (z m)) n
  rw [i,k] at g₁
  apply g₁.trans
  calc
    _ ≤ ∑ _m ∈ Finset.range n, ω s := Finset.sum_le_sum (fun m h => l m (Finset.mem_range.mp h))
    _ = (n:ℝ)*ω s := by simp
    _ ≤ (d/s+1)*ω s := mul_le_mul_of_nonneg_right
      (by simp only [n,Nat.cast_add,Nat.cast_one]; exact add_le_add (Nat.floor_le (by positivity)) le_rfl) p
    _ = _ := by unfold line slope d; ring

theorem control (w : Gauge ω) (c : Controlled ω f) : Controlled (envelope ω) f := by
  intro x y u v
  exact (within_dist (w.envelope_nonneg dist_nonneg)).mpr
    (envelope_ge (fun _ q => w.chain c u v q))

lemma span (w : Gauge ω) (C : Code r M ω) (u : Cube x) (v : Cube y) :
    dist (C.analog x) (C.analog y) ≤ 2 * scale ω := by
  rw [scale,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  have g := (within_dist (w.envelope_nonneg dist_nonneg)).mp (w.control C.control u v)
  exact le_min ((cube_dist (C.bounded u) (C.bounded v)).trans (by norm_num))
    (g.trans (w.diameter ⟨dist_nonneg,cube_dist u v⟩))

theorem constant (w : Gauge ω) (h : scale ω = 0) (C : Code r M ω) (u : Cube x) (v : Cube y) :
    C.analog x = C.analog y := by
  have q := w.span C u v
  rwa [h,mul_zero,dist_le_zero] at q

end
end Channel.Modulus.Gauge
