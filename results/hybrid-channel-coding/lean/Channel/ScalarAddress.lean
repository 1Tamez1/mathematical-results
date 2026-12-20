import Channel.ModCone
import Channel.SeedSpacing

/-! Shift d coordinates and keep one unshifted, continuous input.
The geometric sum for the place values saves a factor n in the speed
bound. This is needed even when the seed count is fixed. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d n : ℕ} {a ε t : ℝ} {x y : Vec (d+1)}

def sub (x : Vec (d+1)) : Vec d := fun i => x i.succ

def digits (n : ℕ) (a : ℝ) (x : Vec (d+1)) : Fin d → ℕ :=
  fun i => ⌊phaseAt n a (sub x) i⌋₊

def rank (n : ℕ) (a : ℝ) (x : Vec (d+1)) := radix n (digits n a x)

def level (n : ℕ) (a : ℝ) (x : Vec (d+1)) : ℝ :=
  2*((n:ℝ)+1)*(rank n a x:ℝ) + n*x 0

def serial (n : ℕ) (a : ℝ) (x : Vec (d+1)) : ℕ :=
  2*(n+1)*rank n a x + bin n (x 0)

lemma digits_eq (n : ℕ) (a : ℝ) (x : Vec (d+1)) (i) :
    digits n a x i = (label n a (sub x) i).toNat := by
  simp only [digits,label,Int.floor_toNat]

lemma digits_limit (n : ℕ) (h : a < 1) (u : Cube x) (i) : digits n a x i ≤ n := by
  apply Nat.le_of_lt_succ
  rw [digits,Nat.floor_lt' (by omega),Nat.cast_succ]
  exact add_lt_add_of_le_of_lt (mul_le_of_le_one_right (by positivity) (u i.succ).2) h

lemma floor_bounds (n : ℕ) (v : 0 ≤ a) (u : Cube x) (i) :
    (digits n a x i:ℝ) ≤ phaseAt n a (sub x) i ∧
      phaseAt n a (sub x) i < (digits n a x i:ℝ)+1 := by
  have t : 0 ≤ phaseAt n a (sub x) i :=
    add_nonneg (mul_nonneg (by positivity) (u i.succ).1) v
  exact ⟨Nat.floor_le t,Nat.lt_floor_add_one _⟩

lemma digit_gap (z : 0 < n) (v : 0 ≤ a) (u : Cube x)
    (w : Within t x y) (i) :
    (digits n a x i:ℝ) ≤ (digits n a y i:ℝ) + n*(t+1/n) := by
  have q := (floor_bounds n v u i).1
  have h := Nat.lt_floor_add_one (phaseAt n a (sub y) i)
  change phaseAt n a (sub y) i < (digits n a y i:ℝ)+1 at h
  simp only [phaseAt,sub] at q h
  rw [mul_add,mul_one_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left (w i.succ).1 (Nat.cast_nonneg (α:=ℝ) n)]

lemma radix_move {q e : Fin d → ℕ} (u : ∀ i, (q i:ℝ) ≤ e i + (n:ℝ)*t) :
    (radix n q:ℝ) ≤ radix n e + (((n:ℝ)+1)^d-1)*t := by
  induction d with
  | zero => simp [radix]
  | succ d ih =>
    have h := ih (q:=fun i => q i.succ) (e:=fun i => e i.succ) (fun i => u _)
    have g := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1)
    rw [radix,radix,pow_succ]
    push_cast
    linarith [u 0]

lemma rank_move (z : 0 < n) (v : 0 ≤ a) (u : Cube x) (w : Within t x y) :
    (rank n a x:ℝ) ≤ rank n a y + (((n:ℝ)+1)^d-1)*(t+1/n) :=
  radix_move (digit_gap z v u w)

lemma rank_total (n : ℕ) (h : a < 1) (u : Cube x) :
    (rank n a x:ℝ)+1 ≤ ((n:ℝ)+1)^d := by
  exact_mod_cast radix_bound (digits_limit n h u)

lemma level_bracket (n : ℕ) (a : ℝ) (u : Cube x) :
    (serial n a x:ℝ) ≤ level n a x ∧ level n a x < (serial n a x:ℝ)+1 := by
  unfold serial level
  push_cast
  exact ⟨add_le_add le_rfl (bin_start n (u 0).1),by linarith [bin_end n (x 0)]⟩

lemma head_gap (z : 0 < n) (q : 1 ≤ n*ε) (v : 0 ≤ a) (h : a < 1)
    (u : Cube x) (b : Cube y) (eq : rank n a x = rank n a y) (i : Fin d) :
    x i.succ ≤ y i.succ + ε := by
  have t := (floor_bounds n v u i).2
  rw [radix_inj (digits_limit n h u) (digits_limit n h b) eq] at t
  have e := (floor_bounds n v b i).1
  simp only [phaseAt,sub] at t e
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith

lemma serial_meas (d n : ℕ) (a : ℝ) : Measurable (serial (d:=d) n a) := by
  have h : Measurable (digits (d:=d) n a) := measurable_pi_lambda _ fun i =>
    (((show Measurable (fun x : Vec (d+1) => x i.succ) from measurable_pi_apply _).const_mul (n:ℝ)).add_const a).nat_floor
  have u : Measurable (fun x : Vec (d+1) => bin n (x 0)) :=
    ((show Measurable (fun x : Vec (d+1) => x 0) from measurable_pi_apply _).const_mul (n:ℝ)).nat_floor
  exact from_signature (h.prodMk u) (fun x y e => by
    obtain ⟨t,z⟩ := Prod.mk.inj e
    simp only [serial,rank,t,z])

end
end Channel.Modulus.Seeded
