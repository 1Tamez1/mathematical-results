import Channel.ScalarZero

/-! All-scale definitions and a single explicit comparison constant. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

/-- Only the dimension parameters enter the loss. -/
def factor (r k : ℕ) :=
  max (max (loss k (r-k)) (expansionLoss r (k-r)))
    (max (max (fiberLoss k (r-k)) (flatLoss k (r-k)))
      (max (scalarFactor (r-1)) (boxLoss r 0)))

/-- Target of the worst-prior and uniform-law comparisons. The zero-noise
branches are explicit and use no limiting convention for reciprocal powers. -/
def riskPrice (r k : ℕ) (N L δ p : ℝ) :=
  if k = 0 then N^r
  else if δ = 0 then
    if k = 1 ∧ p = 0 then N^(r-1) else 1
  else if k < r then price k (r-k) N L δ p else allPrice r k N L δ

structure Admissible (L ε δ p : ℝ) : Prop where
  slope : 1 ≤ L
  acc : 0 < ε
  coarse : ε ≤ 1
  noise : 0 ≤ δ
  bounded : δ ≤ 1
  risk : 0 ≤ p
  half : p ≤ 1/2

abbrev UniformBudget (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ C : RealCode r k M L, Pass C (uniform r) ε δ p

variable {r k m : ℕ} {L ε δ p N T C D : ℝ}

lemma Order.grow {Q : ℕ → Prop} (h : Order Q T C) (a : 0 ≤ T) (b : C ≤ D) :
    Order Q T D := by
  obtain ⟨f,M,c,u⟩ := h
  exact ⟨fun i x => (f i x).trans (mul_le_mul_of_nonneg_right b (by positivity)),
    M,c,u.trans (mul_le_mul_of_nonneg_right b a)⟩

lemma fact_loss (r k : ℕ) : loss k (r-k) ≤ factor r k :=
  (le_max_left _ _).trans (le_max_left _ _)
lemma fact_expand (r k : ℕ) : expansionLoss r (k-r) ≤ factor r k :=
  (le_max_right _ _).trans (le_max_left _ _)
lemma fact_fiber (r k : ℕ) :
    max (fiberLoss k (r-k)) (flatLoss k (r-k)) ≤ factor r k :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma fact_scalar (r k : ℕ) : scalarFactor (r-1) ≤ factor r k :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
lemma fact_box (r k : ℕ) : boxLoss r 0 ≤ factor r k :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
lemma factor_one (r k : ℕ) : 1 ≤ factor r k := (loss_one _ _).trans (fact_loss r k)

lemma zero_expansion (b : r ≤ k) (t : 0 ≤ N) (l : 1 ≤ L) :
    allPrice r k N L 0 = 1 := by
  apply le_antisymm _ (Fold.all_one _ _ _ _ _)
  have f : 0 < L := zero_lt_one.trans_le l
  have v : volumePrice r k N 0 ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with z|z
    · have h : r = 0 := by omega
      simp [volumePrice,z,h]
    simp [volumePrice,zero_pow z.ne']
  rw [allPrice,Nat.sub_eq_zero_of_le b,pow_zero]
  exact max_le (max_le (max_le le_rfl v) le_rfl)
    (pow_le_one₀ (by positivity) (by simp))

lemma all_scales (r k : ℕ) (h : Admissible L ε δ p) :
    Order (AllPoints r k L ε δ) (allPrice r k (1/ε) L δ) (factor r k) := by
  have e := h.acc
  have l := h.slope
  have u := h.coarse
  have z := zero_le_one.trans (Fold.all_one r k (1/ε) L δ)
  rcases le_total k r with a|a
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
    rcases h.noise.eq_or_lt with d|d
    · subst δ
      have f := fact_fiber (k+m) k
      rw [add_tsub_cancel_left] at f
      exact (noiseless_all k m l e u).grow z f
    have f := fact_loss (k+m) k
    rw [add_tsub_cancel_left] at f
    exact (positive_all k m ⟨l,e,d,h.bounded⟩ u).grow z f
  rcases h.noise.eq_or_lt with d|d
  · subst δ
    rw [zero_expansion a (by positivity) l]
    refine ⟨fun _ c => one_le_mul_of_one_le_of_one_le (factor_one r k) c.one,
      1,identity_noiseless a l e.le,by simpa using factor_one r k⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
  have f := fact_expand r (r+m)
  rw [add_tsub_cancel_left] at f
  exact (expansion r m ⟨l,e,d,h.bounded⟩ u h.risk h.half).2.1.grow z f

lemma uniform_no_channels (r : ℕ) (h : Admissible L ε δ p) :
    Order (UniformBudget r 0 L ε δ p) ((1/ε)^r) (boxLoss r 0) := by
  obtain ⟨A,c,b⟩ := (no_channels r δ h.slope h.acc h.coarse h.risk h.half).1.2
  refine ⟨?_,A,c _ (uniform_prior r),b⟩
  rintro M ⟨F,u,E,f,q,g⟩
  have t : Pass F (uniform r) ε 1 p :=
    ⟨u,E,f,q,fun x v d => good_no_channel (g x v d) _⟩
  obtain ⟨G,z⟩ := t.uniform_reliable (meshN 0 L ε 1)
  have w := box_convert h.acc zero_lt_one h.half
    (G.volume ⟨h.slope,h.acc,zero_lt_one,le_rfl⟩ z)
  simpa [volumePrice] using w

lemma worst_uniform_single (g : Worst r k L ε δ p 1) :
    Order (Worst r k L ε δ p) 1 (factor r k) ∧
    Order (UniformBudget r k L ε δ p) 1 (factor r k) := by
  have u : (↑(1:ℕ):ℝ) ≤ factor r k * 1 := by simpa using factor_one r k
  refine ⟨⟨fun _ c => one_le_mul_of_one_le_of_one_le (factor_one _ _) c.one,1,g,u⟩,
    ?_,1,g _ (uniform_prior _),u⟩
  rintro _ ⟨F,_⟩
  exact one_le_mul_of_one_le_of_one_le (factor_one _ _) (code_one F)

end
end Channel
