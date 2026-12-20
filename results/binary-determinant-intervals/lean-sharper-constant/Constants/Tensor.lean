import Constants.Information
import Constants.Kernel

/-! A tensorized bound on a product over a uniformly chosen codeword.
Averaging over disjoint information sets costs no dimension-dependent
factor outside the final power. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule
open scoped Function Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K] [Fintype K]
  {m d h : ℕ} {W : Submodule K (X → K)}

lemma independent_product {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    (f : I → Ω → ℝ) :
    (𝔼 w : I → Ω, ∏ i, f i (w i)) = ∏ i, (𝔼 x, f i x) := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    Fintype.card_fun,prod_const,card_univ,Nat.cast_pow]

lemma coordinates_product {S : Finset X} (dim : finrank K W = S.card)
    (vis : Sees W S) (f : K → ℝ) :
    (𝔼 v : W, ∏ j ∈ S, f (v.val j)) = (𝔼 x, f x)^S.card := by
  let e : W ≃ (S → K) := Equiv.ofBijective _ (restriction_bijective dim vis)
  have he : (𝔼 v : W, ∏ j ∈ S, f (v.val j)) =
      (𝔼 w : S → K, ∏ j, f (w j)) := by
    apply Fintype.expect_equiv e
    intro v
    exact (prod_attach S (fun j => f (v.val j))).symm
  rw [he,independent_product (fun (_ : S) (x : K) => f x),prod_const,card_univ,Fintype.card_coe]

theorem tensor_bound (dist : Far W m) (dim : finrank K W = d) (pd : 0 < d)
    (ph : 0 < h) (room : h*d ≤ m)
    (f : K → ℝ) (nn : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ 1) :
    (𝔼 v : W, ∏ j, f (v.val j)) ≤ (𝔼 x, f x^h)^d := by
  haveI : Nonempty (Fin h) := ⟨⟨0,ph⟩⟩
  obtain ⟨S,good,pair⟩ := disjoint_information dist dim pd room
  have pass (v : W) : ∏ j, f (v.val j) ≤ 𝔼 i, (∏ j ∈ S i, f (v.val j))^h := by
    let T := univ.biUnion S
    apply le_trans (b:=∏ j ∈ T, f (v.val j))
    · rw [←prod_sdiff (subset_univ T)]
      apply mul_le_of_le_one_left (prod_nonneg fun _ _ => nn _)
      simpa using prod_le_prod (s:=univ \ T) (fun j _ => nn (v.val j)) (fun j _ => le (v.val j))
    have dis : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint S :=
      fun _ _ _ _ ne => pair ne
    unfold T
    rw [prod_biUnion dis]
    simpa only [Fintype.card_fin] using
      product_average (fun i => ∏ j ∈ S i, f (v.val j)) (fun _ => prod_nonneg fun _ _ => nn _)
  apply (expect_le_expect (s:=univ) (fun v _ => pass v)).trans
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro i _
  simp_rw [← Finset.prod_pow]
  rw [coordinates_product (dim.trans (good i).1.symm) (good i).2 (fun x => f x ^ h), (good i).1]

variable {p a k : ℕ} [Fact p.Prime]
lemma code_moment {V : Submodule (ZMod p) (X → ZMod p)}
    (dist : Far V m) (dim : finrank (ZMod p) V = d) (pd : 0 < d) (ph : 0 < h)
    (room : h*d ≤ m) (ev : a*h = 2*k) :
    (𝔼 v : V, ∏ j, ray (v.val j)^a) ≤ (1/(p:ℝ) + 1/√(3*k+1:ℝ))^d := by
  apply (tensor_bound dist dim pd ph room (fun x => ray x ^ a)
    (fun x => pow_nonneg (ray_nn _) _) (fun x => pow_le_one₀ (ray_nn _) (ray_le _))).trans
  simp_rw [←pow_mul,ev]
  exact pow_le_pow_left₀ (expect_nonneg fun _ _ => pow_nonneg (ray_nn _) _) (ray_bound k) _

end
end BD.Optim
