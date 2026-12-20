import Presentation.SlotUniversal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact real-valued target prices. We index dimensions as r = k + m
when there is no expansion, so m + (k-j+1) = r-j+1 for a valid stage.
N is a real resolution, with no integrality assumption. -/
namespace Channel
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

def volumePrice (r k : ℕ) (N δ : ℝ) := N^r * δ^k

def floorPrice (r k : ℕ) (N δ : ℝ) := max 1 (volumePrice r k N δ)

def speedPrice (r : ℕ) (N L δ : ℝ) := (N*δ/L)^r

def allPrice (r k : ℕ) (N L δ : ℝ) :=
  max (max (floorPrice r k N δ) (N^(r-k))) (speedPrice r N L δ)

def exposure (L p : ℝ) (j : ℕ) := max 1 (1 / (L * p ^ (j:ℝ)⁻¹))

def stagePrice (k m : ℕ) (N L δ p : ℝ) (j : ℕ) :=
  N^(m+(k-j+1)) * (δ * exposure L p j)^(k-j+1)

def offers (k m : ℕ) (N L δ p : ℝ) :=
  insert (N^m) ((Icc 1 k).image (stagePrice k m N L δ p))

def best (k m : ℕ) (N L δ p : ℝ) :=
  if p = 0 then N^m else
    (offers k m N L δ p).min' ⟨N^m, mem_insert_self _ _⟩

def price (k m : ℕ) (N L δ p : ℝ) :=
  max (floorPrice (k+m) k N δ) (best k m N L δ p)

variable {j k m n r : ℕ} {N L δ p ε R x : ℝ}

lemma stage_formula (v : j ≤ k) :
    stagePrice k m N L δ p j =
    N^(k+m-j+1) * (δ * max 1 (1 / (L * p ^ (1 / (j:ℝ)))))^(k-j+1) := by
  rw [stagePrice,exposure,one_div (j:ℝ),show m+(k-j+1) = k+m-j+1 by omega]

lemma stage_factor (k m : ℕ) (N L δ p : ℝ) (j : ℕ) :
    stagePrice k m N L δ p j = N^m * (N*δ*exposure L p j)^(k-j+1) := by
  rw [stagePrice,pow_add,mul_assoc,← mul_pow,← mul_assoc]

lemma best_flat (k m : ℕ) (N L δ p : ℝ) : best k m N L δ p ≤ N^m := by
  unfold best
  split
  · exact le_rfl
  exact min'_le _ _ (mem_insert_self _ _)

lemma best_stage (m : ℕ) (N L δ : ℝ) (u : 0 < j) (v : j ≤ k) (t : 0 < p) :
    best k m N L δ p ≤ stagePrice k m N L δ p j := by
  rw [best,if_neg t.ne']
  exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_Icc.mpr ⟨u,v⟩)))

lemma best_cases (k m : ℕ) (N L δ : ℝ) (t : 0 ≤ p) :
    best k m N L δ p = N^m ∨ ∃ j, 0 < j ∧ j ≤ k ∧ 0 < p ∧
      best k m N L δ p = stagePrice k m N L δ p j := by
  rcases t.eq_or_lt with h|h
  · exact Or.inl (by simp [best,← h])
  have q : best k m N L δ p ∈ offers k m N L δ p := by
    rw [best,if_neg h.ne']
    exact min'_mem _ _
  rcases mem_insert.mp q with a|a
  · exact Or.inl a
  obtain ⟨j,u,e⟩ := mem_image.mp a
  exact Or.inr ⟨j,(mem_Icc.mp u).1,(mem_Icc.mp u).2,h,e.symm⟩

lemma price_one (k m : ℕ) (N L δ p : ℝ) : 1 ≤ price k m N L δ p :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma price_volume (k m : ℕ) (N L δ p : ℝ) :
    volumePrice (k+m) k N δ ≤ price k m N L δ p :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma price_flat (k m : ℕ) (N L δ p : ℝ) :
    price k m N L δ p ≤ max (floorPrice (k+m) k N δ) (N^m) :=
  max_le_max le_rfl (best_flat _ _ _ _ _ _)

lemma volume_factor (k m : ℕ) (N δ : ℝ) :
    volumePrice (k+m) k N δ = N^m * (N*δ)^k := by
  rw [volumePrice,pow_add,mul_pow]
  ring

lemma allPrice_reduced (k m : ℕ) (z : 0 ≤ N) (d : 0 ≤ δ) (t : δ ≤ 1) (u : 1 ≤ L) :
    allPrice (k+m) k N L δ = max (floorPrice (k+m) k N δ) (N^m) := by
  rw [allPrice,add_tsub_cancel_left,max_eq_left]
  have h : N*δ/L ≤ N*δ := div_le_self (by positivity) u
  refine le_trans (pow_le_pow_left₀ (by have := zero_lt_one.trans_le u; positivity) h _) ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d t (Nat.le_add_right k m))
    (pow_nonneg z _)).trans ((le_max_right _ _).trans (le_max_left _ _))

lemma price_perfect (k m : ℕ) (z : 0 ≤ N) (d : 0 ≤ δ) (t : δ ≤ 1) (u : 1 ≤ L) :
    price k m N L δ 0 = allPrice (k+m) k N L δ := by
  simp [price,best,allPrice_reduced k m z d t u]

lemma price_high (k m : ℕ) (L p : ℝ) (z : 0 ≤ N) (f : 1 ≤ N*δ) :
    price k m N L δ p = floorPrice (k+m) k N δ := by
  apply max_eq_left
  refine (best_flat _ _ _ _ _ _).trans (le_trans ?_ (le_max_right _ _))
  rw [volume_factor]
  exact le_mul_of_one_le_right (pow_nonneg z m) (one_le_pow₀ f)

lemma exposure_pos (L p : ℝ) (j : ℕ) : 0 < exposure L p j :=
  zero_lt_one.trans_le (le_max_left _ _)

lemma exposure_iff (a : 0 < L) (t : 0 < p) (h : 0 < j) (u : 0 ≤ x) :
    x * exposure L p j ≤ 1 ↔ x ≤ 1 ∧ x^j ≤ L^j * p := by
  have z : 0 < p ^ (j:ℝ)⁻¹ := Real.rpow_pos_of_pos t _
  have f : 0 < L * p ^ (j:ℝ)⁻¹ := mul_pos a z
  rw [exposure,mul_max_of_nonneg _ _ u,max_le_iff,mul_one,← mul_div_assoc,mul_one,
    div_le_iff₀ f,one_mul,← pow_le_pow_iff_left₀ u f.le h.ne',mul_pow,
    Real.rpow_inv_natCast_pow t.le h.ne']

lemma level_control (v : 0 < ε) (w : ε ≤ 1) :
    1 ≤ 1/ε ∧ 1/ε ≤ (levels ε:ℝ) ∧ (levels ε:ℝ) ≤ 2*(1/ε) ∧
    (levels ε:ℝ)+1 ≤ 3*(1/ε) := by
  obtain ⟨_,a,b⟩ := levels_bounds v w
  have t := (one_le_div v).mpr w
  have g : (levels ε:ℝ) ≤ 2/ε := (le_div_iff₀ v).mpr b
  rw [show 2/ε = 2*(1/ε) by ring] at g
  exact ⟨t,(div_le_iff₀ v).mpr a,g,by linarith⟩

end
end Channel
