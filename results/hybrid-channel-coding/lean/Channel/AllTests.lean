import Channel.TestMinimum
import Channel.PublicOrders

/-! The finite test extends to arbitrary channel dimension. For extra
outputs the sensitivity estimate is on the very same grid. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

theorem test_scales (r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) :
    Order (Test r k L ε δ p) (riskPrice r k (1/ε) L δ p) (factor r k) := by
  obtain ⟨A,u,v⟩ := (risk_scales r k h).1.2
  refine ⟨?_,A,u _ (grid_prior _ _),v⟩
  rintro M ⟨F,z⟩
  have t : RangeOK L ε δ := ⟨h.slope,h.acc,d,h.bounded⟩
  have a := z.grid_reliable
  by_cases b : k = 0
  · subst k
    simp only [riskPrice,if_true]
    have w := box_convert h.acc d h.half (F.volume t a)
    simp only [volumePrice,pow_zero,mul_one] at w
    exact w.trans (mul_le_mul_of_nonneg_right (fact_box r 0) (by positivity))
  rw [riskPrice,if_neg b,if_neg d.ne']
  rcases lt_or_ge k r with g|g
  · rw [if_pos g]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le g.le
    have e := fact_loss (k+m) k
    rw [add_tsub_cancel_left] at e ⊢
    exact (grid_lower F t h.coarse h.half a).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans e) (by positivity))
  rw [if_neg (not_lt.mpr g)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le g
  have e := fact_expand r (r+m)
  rw [add_tsub_cancel_left] at e
  exact (expansion_lower t h.half a).trans (mul_le_mul_of_nonneg_right e (by positivity))

theorem all_dimensions_test (r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) :
    let G := MG r k L ε δ p
    let B := Mp r k L ε δ p
    let R := Mlot r k L ε δ p
    let U := Mpub r k L ε δ p
    let D := smallCost r k * factor r k
    G ≤ B ∧ B ≤ R ∧ R ≤ U ∧ (U:ℝ) ≤ D*G ∧
    ∃ A P, Shared r k L ε δ p A P ∧ p*P ≤ D ∧ (A:ℝ) ≤ D*G ∧
      (p = 0 → Shared r k L ε δ p A 1) := by
  have w := (test_scales r k h d).1 _ (test_attained _ _ h)
  obtain ⟨A,P,f,b,e⟩ := finite_upper r k h (Or.inl d)
  have x := zero_le_one.trans (small_one r k)
  have a := e.trans (mul_le_mul_of_nonneg_left w x)
  rw [← mul_assoc] at a
  have u := min_spec (Q:=FinitePublic r k L ε δ p) ⟨A,f.finite_public⟩
  have m := u.lottery (zero_le_one.trans h.slope)
  have y := min_spec (Q:=Lottery r k L ε δ p) ⟨_,m⟩
  exact ⟨test_le_worst _ _ h,min_le_code (y.worst h.acc.le h.noise),min_le_code m,
    (Nat.cast_le.mpr (min_le_code f.finite_public)).trans a,
    A,P,f,b.trans (le_mul_of_one_le_right x (factor_one r k)),a,
    fun z => (f.all_of_small (by rw [z,zero_mul]; exact zero_lt_one)).shared h.risk⟩

end
end Channel
