import Channel.GridCompress

/-! The exact order of the necessary digital alphabet at arbitrary
regular-grid resolution. Both comparison constants are dimension-only. -/
namespace Channel.Regular
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {n r k B M D : ℕ} {a L ε δ p : ℝ} {C : RealCode r k M L}

lemma radix (n : ℕ) (L : ℝ) (d : 0 < δ) :
    ∃ B : ℕ, 0 < B ∧ noise n L δ ≤ 32*δ*B ∧
      (B = 1 ∨ 16*δ*B ≤ noise n L δ ∧ noise n L δ ≤ L*space n) := by
  let a := noise n L δ
  by_cases z : a ≤ 32*δ
  · exact ⟨1,by decide,by simpa using z,Or.inl rfl⟩
  let B := ⌊a/(16*δ)⌋₊
  have b : 0 < a := by linarith
  have e : 0 < 16*δ := by positivity
  have j := (le_div_iff₀ e).mp (Nat.floor_le (by positivity : 0 ≤ a/(16*δ)))
  have g : a < ((B:ℝ)+1)*(16*δ) :=
    (div_lt_iff₀ e).mp (Nat.lt_floor_add_one (a/(16*δ)))
  have v : 0 < (B:ℝ) * δ := by linarith
  refine ⟨B,?_,by change a ≤ _; linarith,
    Or.inr ⟨by rw [mul_comm]; exact j,noise_small (by change δ < a; linarith)⟩⟩
  exact Nat.cast_pos (α:=ℝ) |>.mp (pos_of_mul_pos_left v d.le)

lemma divide_cost (M k : ℕ) (b : 0 < B) (e : 0 < a)
    (w : a ≤ 32*δ*B) :
    ∃ D : ℕ, M ≤ D*B^k ∧ (D:ℝ) ≤ 1 + 32^k * M * (δ/a)^k := by
  have v : 0 < (B:ℝ)^k := by positivity
  let z := (M:ℝ) / (B:ℝ)^k
  refine ⟨⌈z⌉₊,?_,?_⟩
  · have h := (div_le_iff₀ v).mp (Nat.le_ceil z)
    exact_mod_cast h
  have t : 1/(B:ℝ) ≤ 32*(δ/a) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) e,one_mul]
    exact w
  have q : z ≤ 32^k * M * (δ/a)^k := by
    have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t k)
      (by positivity : 0 ≤ (M:ℝ))
    rw [div_pow,one_pow,mul_one_div,mul_pow] at j
    exact j.trans_eq (by ring)
  have p : 0 ≤ z := by unfold z; positivity
  linarith [Nat.ceil_lt_add_one p]

def upperCost (r k : ℕ) := 1 + 32^k * factor r k * 3^r

lemma upper_one (r k : ℕ) : 1 ≤ upperCost r k := by
  have b := zero_le_one.trans (factor_one r k)
  exact le_add_of_nonneg_right (by positivity)

theorem upper (n r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) :
    ∃ D, Trial n r k L ε δ p D ∧ (D:ℝ) ≤ upperCost r k * rate n r k L ε δ p := by
  let a := noise n L δ
  let e := tol n ε
  have l := zero_le_one.trans h.slope
  obtain ⟨de,be⟩ := tol_bounds n h.coarse
  obtain ⟨da,ba⟩ := noise_bounds n L h.bounded
  have pa : 0 < a := d.trans_le da
  have pe : 0 < e := de
  have t : Admissible L (e/3) a p :=
    ⟨h.slope,by positivity,by change e ≤ 1 at be; linarith,pa.le,ba,h.risk,h.half⟩
  obtain ⟨M,w,z⟩ := (risk_scales r k t).1.2
  obtain ⟨B,b,v,g⟩ := radix n L d
  obtain ⟨D,s,j⟩ := divide_cost M k b pa v
  refine ⟨D,compress l h.acc.le d da ba (w _ (grid_prior n r)) g s,j.trans ?_⟩
  have y : 1 / (e/3) ≤ 3 * (1/e) := by rw [div_div_eq_mul_div]; ring_nf; exact le_rfl
  have c := risk_scalable r k l pa.le h.risk (by positivity : 0 ≤ 1 / (e/3))
    (by positivity : 0 ≤ 1/e) (by norm_num : (1:ℝ) ≤ 3) y
  have pos := zero_le_one.trans (factor_one r k)
  have f := z.trans (mul_le_mul_of_nonneg_left c pos)
  have i : 1 ≤ rate n r k L ε δ p := le_max_left _ _
  rw [upperCost,add_mul,one_mul]
  refine add_le_add i ?_
  calc
    _ ≤ 32^k * (factor r k * (3^r * riskPrice r k (1/e) L a p)) * (δ/a)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by positivity)) (by positivity)
    _ = 32^k * factor r k * 3^r * (riskPrice r k (1/e) L a p * (δ/a)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

def cost (r k : ℕ) := max (lowerCost r k) (upperCost r k)

theorem grid_order (r k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (L ε δ p : ℝ), Admissible L ε δ p → 0 < δ →
      Order (Trial n r k L ε δ p) (rate n r k L ε δ p) K := by
  refine ⟨cost r k,(lower_one r k).trans (le_max_left _ _),?_⟩
  intro n L ε δ p h d
  obtain ⟨D,u,v⟩ := upper n r k h d
  exact ⟨fun M q => (lower h d q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    D,u,v.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (le_max_left _ _)))⟩

end
end Channel.Regular
