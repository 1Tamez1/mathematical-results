import Channel.ModGridRelay

/-! The value of every regular scalar test at positive noise.
The constants are independent of the concave modulus. -/
namespace Channel.Modulus.Mesh
open MeasureTheory Regular
noncomputable section

variable {n m M : ℕ} {a ε δ p : ℝ} {ω : ℝ → ℝ}

def fee (n m : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) :=
  max 1 (Modulus.rate m ω (tol n ε) (burst n ω δ) p * (δ / burst n ω δ))

lemma rate_stable (m : ℕ) (s : Shape ω) (d : 0 < δ) (z : 0 ≤ p) (e : p ≤ 1) :
    Stable (1+m) (fun u => Modulus.rate m ω u δ p) := by
  simpa only [total,if_neg d.ne'] using total_stable m s d.le z e

def lowerCost (m : ℕ) := 2^(1+m) * Modulus.factor m * 10

lemma lower_one (m : ℕ) : 1 ≤ lowerCost m :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (factor_ge m)) (by norm_num)

theorem lower (s : Shape ω) (h : Admissible 1 ε δ p) (d : 0 < δ)
    (w : Grid (1+m) ω n ε δ p M) :
    fee n m ω ε δ p ≤ lowerCost m * M := by
  obtain ⟨C,c⟩ := w
  refine max_le (one_le_mul_of_one_le_of_one_le (lower_one _) C.one) ?_
  let a := burst n ω δ
  let e := tol n ε
  let u := min 1 (2 * e)
  obtain ⟨de,be⟩ := tol_bounds n h.coarse
  obtain ⟨da,ba⟩ := burst_bounds n ω h.bounded
  have pa : 0 < a := d.trans_le da
  have pu : 0 < u := lt_min zero_lt_one (by have z : 0 < e := de; positivity)
  have v := (short_positive s m pu (min_le_left _ _) pa ba h.risk h.half).2.1 _
    ⟨_,grid_to_uniform s d h.acc c⟩
  have g := rate_stable m s pa h.risk (by linarith [h.half]) de be pu
    (min_le_left _ _) (by norm_num : (1:ℝ) ≤ 2) (min_le_right _ _)
  have b : (toll a δ:ℝ)*(δ/a) ≤ 10 := by
    rw [← mul_div_assoc,div_le_iff₀ pa]
    exact (toll_valid d da).2
  have q : 0 ≤ Modulus.factor m := zero_le_one.trans (factor_ge _)
  calc
    _ ≤ (2:ℝ)^(1+m) * (Modulus.factor m * (M * toll a δ : ℕ)) * (δ/a) :=
      mul_le_mul_of_nonneg_right (g.trans (mul_le_mul_of_nonneg_left v (by positivity)))
        (by positivity)
    _ = 2^(1+m) * Modulus.factor m * ((toll a δ:ℝ)*(δ/a)) * M := by
      rw [Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity))
      (by positivity)

def upperCost (m : ℕ) := 1 + 32 * Modulus.factor m * 3^(1+m)

lemma upper_one (m : ℕ) : 1 ≤ upperCost m := by
  have b := zero_le_one.trans (factor_ge m)
  exact le_add_of_nonneg_right (by positivity)

theorem upper (n m : ℕ) (s : Shape ω) (h : Admissible 1 ε δ p) (d : 0 < δ) :
    ∃ D, Grid (1+m) ω n ε δ p D ∧ (D:ℝ) ≤ upperCost m * fee n m ω ε δ p := by
  let a := burst n ω δ
  let e := tol n ε
  obtain ⟨de,be⟩ := tol_bounds n h.coarse
  obtain ⟨da,ba⟩ := burst_bounds n ω h.bounded
  have pa : 0 < a := d.trans_le da
  have pe : 0 < e := de
  have ve : e/3 ≤ 1 := by change e ≤ 1 at be; linarith
  obtain ⟨M,w,z⟩ := (Modulus.positive s m (by positivity : 0 < e/3) ve pa ba h.risk h.half).1.2
  obtain ⟨B,b,v,g⟩ := base n ω d
  obtain ⟨D,l,j⟩ := divide_cost M 1 b pa v
  rw [pow_one,pow_one] at j
  refine ⟨D,compress s h.acc.le d da ba (w _ (grid_prior n (1+m))) g l,j.trans ?_⟩
  have c := rate_stable m s pa h.risk (by linarith [h.half])
    (by positivity : 0 < e/3) ve de be (by norm_num : (1:ℝ) ≤ 3) (by change e ≤ _; linarith)
  have pos := zero_le_one.trans (factor_ge m)
  have f := z.trans (mul_le_mul_of_nonneg_left c pos)
  have i : 1 ≤ fee n m ω ε δ p := le_max_left _ _
  rw [upperCost,add_mul,one_mul]
  refine add_le_add i ?_
  calc
    _ ≤ 32 * (Modulus.factor m * (3^(1+m) * Modulus.rate m ω e a p)) * (δ/a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by positivity)) (by positivity)
    _ = 32 * Modulus.factor m * 3^(1+m) * (Modulus.rate m ω e a p * (δ/a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

def cost (m : ℕ) := max (lowerCost m) (upperCost m)

theorem grid_order (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ω, Shape ω → ∀ (n : ℕ) (ε δ p : ℝ), Admissible 1 ε δ p → 0 < δ →
      Order (Grid (1+m) ω n ε δ p) (fee n m ω ε δ p) K := by
  refine ⟨cost m,(lower_one m).trans (le_max_left _ _),?_⟩
  intro ω s n ε δ p h d
  obtain ⟨D,u,v⟩ := upper n m s h d
  exact ⟨fun M q => (lower s h d q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    D,u,v.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (le_max_left _ _)))⟩

theorem fine (m : ℕ) (g : space n ≤ ε) (u : ω (space n) ≤ δ) (d : 0 < δ) (p : ℝ) :
    fee n m ω ε δ p = Modulus.rate m ω ε δ p := by
  have b : burst n ω δ = δ := max_eq_left ((min_le_right _ _).trans u)
  rw [fee,b,tol,max_eq_left g,div_self d.ne',mul_one,max_eq_right (rate_ge _ _ _ _ _)]

end
end Channel.Modulus.Mesh
