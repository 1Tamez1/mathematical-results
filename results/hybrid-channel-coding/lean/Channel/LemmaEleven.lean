import Channel.EncoderBoxes

/-! Literal finite encoder inequality (19), including the cardinality
bound. Only the k+2 entries listed in the paper are constrained.
Truncate the sequence at k to obtain a common period for the offsets. -/
namespace Channel
open Presentation.Mesh Finset
noncomputable section

variable {k r n t d M B i : ℕ} {R : ℕ → ℕ}

lemma finite_scales (a : R 0 = 1) (nested : ∀ i < k, R i ≤ R (i+1) ∧ R i ∣ R (i+1)) :
    Scales (fun i => R (min i k)) (R k) ∧ 0 < R k := by
  let S := fun i => R (min i k)
  have st : S 0 = 1 := by simp [S,a]
  have next (i) : S i ≤ S (i+1) ∧ S i ∣ S (i+1) := by
    rcases lt_or_ge i k with v|v
    · simpa only [S,min_eq_left v.le,min_eq_left (show i+1 ≤ k from v)] using nested i v
    simp [S,min_eq_right v,min_eq_right (v.trans (Nat.le_succ _))]
  have mono : Monotone S := monotone_nat_of_le_succ (fun i => (next i).1)
  have pos (i) : 0 < S i := (show 0 < S 0 by rw [st]; decide).trans_le (mono (Nat.zero_le i))
  have div {i j : ℕ} (h : i ≤ j) : S i ∣ S j := by
    induction j, h using Nat.le_induction with
    | base => exact dvd_refl _
    | succ j _ ih => exact dvd_trans ih (next j).2
  have v : S k = R k := by simp [S]
  refine ⟨⟨st,pos,mono,fun i => (next i).2,?_⟩,v ▸ pos k⟩
  intro i
  have m := div (min_le_right i k)
  simpa only [S,min_self,min_assoc] using m

lemma regular_sum {S : ℕ → ℕ} (b : k ≤ r)
    (e : ∀ i ≤ k+1, S i = R i) :
    uniformCost k (standard n r d M) S =
      ∑ i ∈ range (k+1), ((i:ℝ)+2)^r * loadRatio n r k d M *
        (width n d * R (i+1))^(k-i) := by
  apply sum_congr rfl
  intro i hi
  have a : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [e (i+1) (by omega),standard,rate,loadRatio,
    show r-i=r-k+(k-i) by omega,pow_add,mul_pow]
  ring

lemma sparse_identity (n r k B j : ℕ) (u : i ≤ r) :
    sparseCost n r k B i * ((j:ℝ)^i)⁻¹ =
      (4*(k:ℝ)+2)^k * (((i:ℝ)+2)^r * fraction n r B *
        (((n+1:ℕ):ℝ)/j)^i) := by
  have q : 0 < ((n+1:ℕ):ℝ) := by positivity
  have e : (mult k:ℝ) = (4*(k:ℝ)+2)^k := by
    unfold mult
    push_cast
    congr 1
    ring
  rw [sparseCost,rate,fraction,width,Nat.cast_mul,e]
  rw [show (2*0+1:ℕ)=1 by decide,Nat.cast_one,div_pow,one_pow,div_pow,
    show ((n+1:ℕ):ℝ)^r = ((n+1:ℕ):ℝ)^(r-i)*((n+1:ℕ):ℝ)^i by
      rw [← pow_add,Nat.sub_add_cancel u]]
  rw [div_eq_mul_inv (1:ℝ),div_eq_mul_inv (B:ℝ),div_eq_mul_inv (((n+1:ℕ):ℝ)^i),
    mul_inv_rev,one_mul]
  have a : ((n+1:ℕ):ℝ)^i ≠ 0 := by positivity
  conv_lhs => rw [← mul_one (_*_),← inv_mul_cancel₀ a]
  ring

lemma exceptional_sum {S : ℕ → ℕ} (b : k ≤ r)
    (e : ∀ i ≤ k+1, S i = R i) :
    errorCost t k (sparseCost n r k B) S =
      (4*(k:ℝ)+2)^k * ∑ i ∈ range (k+1), if i = 0 ∨ R i ≤ t then
        ((i:ℝ)+2)^r * fraction n r B * (((n+1:ℕ):ℝ)/R i)^i else 0 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have a : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [discount,e i (by omega)]
  by_cases z : i = 0 ∨ R i ≤ t
  · rw [if_pos z,if_neg (by omega : ¬ (t < R i ∧ 0 < i))]
    exact sparse_identity n r k B _ (a.trans b)
  rw [if_neg z,if_pos (by omega : t < R i ∧ 0 < i),mul_zero,mul_zero]

theorem lemma_eleven (A : Encoder n r t k d M) (b : k ≤ r) (s : R 0 = 1)
    (nested : ∀ i < k, R i ≤ R (i+1) ∧ R i ∣ R (i+1)) (z : R (k+1) = R k) :
    let w := width n d
    let bad := fraction n r A.bad.card
    let U := (M:ℝ)*w^(r-k)
    let H := (2*(k:ℝ)+1)^k * ((k:ℝ)+2)^2
    let J := (4*(k:ℝ)+2)^k
    (1/H ≤ (∑ i ∈ range (k+1), ((i:ℝ)+2)^r * U * (w * R (i+1))^(k-i)) +
      J * ∑ i ∈ range (k+1), if i = 0 ∨ R i ≤ t then
        ((i:ℝ)+2)^r * bad * (((n+1:ℕ):ℝ)/R i)^i else 0) ∧
    (n+1)^r ≤ A.bad.card + M * (1+min n t)^k * (d+1)^r := by
  obtain ⟨a,p⟩ := finite_scales s nested
  have e : ∀ i ≤ k+1, (fun i => R (min i k)) i = R i := by
    intro i hi
    rcases le_or_gt i k with v|v
    · simp [min_eq_left v]
    rw [show i = k+1 by omega]
    simp [z]
  have h := A.converse b a p
  rw [regular_sum b e,exceptional_sum b e,Presentation.Mesh.factor] at h
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  dsimp only
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact h
  exact A.volume.trans_eq (by ring)

end
end Channel
