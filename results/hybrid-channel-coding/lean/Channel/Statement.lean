import Channel.TheoremOne
import Channel.Blocked

/-! Literal rate expressions and endpoint identifications. Natural
subtraction in the all-input price can be replaced by ordinary division
of the positive powers, even when there are extra outputs. -/
namespace Channel
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {r k m : ℕ} {N L ε δ p : ℝ}

theorem formula_two (r k : ℕ) (n : 1 ≤ N) (L δ : ℝ) :
    allPrice r k N L δ =
      max (max (max 1 (N^r*δ^k)) (N^r/N^k)) ((N*δ/L)^r) := by
  have t := zero_lt_one.trans_le n
  unfold allPrice floorPrice volumePrice speedPrice
  rcases le_total k r with a|a
  · rw [pow_sub₀ _ t.ne' a, div_eq_mul_inv (N^r) (N^k)]
  have e : N^r/N^k ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ n a)
  rw [Nat.sub_eq_zero_of_le a,pow_zero,max_eq_left (le_max_left _ _),
    max_eq_left (e.trans (le_max_left _ _))]

lemma no_output_price (r : ℕ) (n : 1 ≤ N) (l : 1 ≤ L) (d : 0 ≤ δ) (b : δ ≤ 1) :
    allPrice r 0 N L δ = N^r := by
  have z := allPrice_reduced 0 r (zero_le_one.trans n) d b l
  simpa only [zero_add,floorPrice,volumePrice,pow_zero,mul_one,
    max_eq_right (one_le_pow₀ n),max_self] using z

theorem same_price (r k : ℕ) (n : 1 ≤ N) (l : 1 ≤ L) (d : 0 ≤ δ) (b : δ ≤ 1)
    (w : r ≤ k ∨ (p = 0 ∧ 0 < δ)) :
    riskPrice r k N L δ p = allPrice r k N L δ := by
  rw [riskPrice]
  by_cases a : k = 0
  · rw [if_pos a,a,no_output_price _ n l d b]
  rw [if_neg a]
  have z := zero_le_one.trans n
  rcases d.eq_or_lt with e|e
  · subst δ
    have q := w.resolve_right (fun v => (lt_irrefl _ v.2))
    rw [if_pos rfl,zero_expansion q z l]
    split
    next v => rw [Nat.sub_eq_zero_of_le (q.trans v.1.le),pow_zero]
    rfl
  rw [if_neg e.ne']
  rcases lt_or_ge k r with q|q
  · rw [if_pos q,(w.resolve_left q.not_ge).1]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q.le
    rw [add_tsub_cancel_left,price_perfect _ _ z d b l]
  rw [if_neg (not_lt.mpr q)]

theorem same_order (r k : ℕ) (h : Admissible L ε δ p)
    (w : r ≤ k ∨ (p = 0 ∧ 0 < δ)) :
    Mp r k L ε δ p ≤ Mall r k L ε δ ∧
    (Mall r k L ε δ : ℝ) ≤ (factor r k)^2 * Mp r k L ε δ p := by
  obtain ⟨⟨_,u,_⟩,⟨v,_,b⟩,_⟩ := least_sizes r k h
  rw [same_price _ _ ((one_le_div h.acc).mpr h.coarse) h.slope h.noise h.bounded w] at u
  exact ⟨min_le_code (v.worst h.risk),b.trans ((mul_le_mul_of_nonneg_left u
    (zero_le_one.trans (factor_one r k))).trans_eq (by rw [sq,mul_assoc]))⟩

theorem formula_three (a : 0 < k) (b : k < r) (d : 0 ≤ δ) (q : 0 < p) (N L : ℝ) :
    riskPrice r k N L δ p =
      max (max 1 (N^r * δ^k))
        ((insert (N^(r-k)) ((Finset.Icc 1 k).image
          (fun j => N^(r-j+1) * (δ * max 1 (1/(L*p^(1/(j:ℝ)))))^(k-j+1)))).min'
            ⟨_,Finset.mem_insert_self _ _⟩) := by
  rcases d.eq_or_lt with z|z
  · subst δ
    rw [riskPrice,if_neg a.ne',if_pos rfl,if_neg (fun h => q.ne' h.2),
      zero_pow a.ne',mul_zero,max_eq_left zero_le_one,eq_comm,max_eq_left_iff]
    refine le_trans (min'_le _ _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,a⟩)))) ?_
    simp
  exact exceptional_price a b z q N

theorem formula_criterion (a : 0 < k) (b : k < r) (h : Admissible L ε δ p) (q : 0 < p) :
    let N := 1/ε
    let D := factor r k
    let T := max (max 1 (N^r * δ^k))
        ((insert (N^(r-k)) ((Finset.Icc 1 k).image
          (fun j => N^(r-j+1) * (δ * max 1 (1/(L*p^(1/(j:ℝ)))))^(k-j+1)))).min'
            ⟨_,Finset.mem_insert_self _ _⟩)
    T ≤ D * Mp r k L ε δ p ∧ (Mp r k L ε δ p:ℝ) ≤ D*T ∧
    Worst r k L ε δ p (Mp r k L ε δ p) ∧
    ∀ M (C : RealCode r k M L), Pass C (uniform r) ε δ p → T ≤ D*M := by
  have g := least_sizes r k h
  dsimp only at g ⊢
  rw [← formula_three a b h.noise q]
  exact ⟨g.1.2.1,g.1.2.2,g.1.1,g.2.2⟩

end
end Channel
