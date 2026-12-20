import Channel.FiniteSearch

/-! A purely arithmetic finite search gives an estimator of the optimal
alphabet at positive noise. The guarantee is uniform in the common
denominator. No real numbers are evaluated by the estimator. -/
namespace Channel.Sample
open Presentation.Mesh MeasureTheory Regular

variable {Q l e d b : ℕ}

def binsInt (k Q d : ℕ) := ((k+k+1)*Q+d-1)/d
def meshInt (k Q l e d : ℕ) := max (Q/e) (l*binsInt k Q d / Q)
def estimate (r k Q l e d b : ℕ) :=
  optimum (meshInt k Q l e d) r k Q l e d b

lemma floor_ratio (a : ℕ) (u : 0 < d) :
    ⌊(a:ℝ)/d⌋₊ = a/d := by
  have f (m : ℕ) : m ≤ ⌊(a:ℝ)/d⌋₊ ↔ m ≤ a/d := by
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity),Nat.le_div_iff_mul_le u]
    exact_mod_cast Iff.rfl
  exact ((f _).mp le_rfl).antisymm ((f _).mpr le_rfl)

lemma ceil_ratio (a : ℕ) (u : 0 < d) :
    ⌈(a:ℝ)/d⌉₊ = (a+d-1)/d := by
  have f (m : ℕ) : ⌈(a:ℝ)/d⌉₊ ≤ m ↔ (a+d-1)/d ≤ m := by
    rw [Nat.ceil_le,div_le_iff₀ (by positivity),Nat.div_le_iff_le_mul u,
      ← Nat.cast_mul,Nat.cast_le]
    omega
  exact ((f _).mpr le_rfl).antisymm ((f _).mp le_rfl)

lemma bins_eq (k : ℕ) (p : 0 < Q) (t : 0 < d) :
    bins k ((d:ℝ)/Q) = binsInt k Q d := by
  rw [bins,binsInt,← ceil_ratio _ t]
  congr 1
  push_cast
  field_simp

lemma mesh_eq (k l : ℕ) (p : 0 < Q) (u : 0 < e) (t : 0 < d) :
    meshN k (l/(Q:ℝ)) (e/(Q:ℝ)) (d/(Q:ℝ)) = meshInt k Q l e d := by
  rw [meshN,bins_eq _ p t,meshInt,Nat.floor_mono.map_max,← floor_ratio _ u,
    ← floor_ratio _ p,one_div,inv_div,div_mul_eq_mul_div,← Nat.cast_mul]

theorem estimate_eq (r k l b : ℕ) (p : 0 < Q) (u : 0 < e) (t : 0 < d) :
    estimate r k Q l e d b = MG r k (l/(Q:ℝ)) (e/(Q:ℝ)) (d/(Q:ℝ)) (b/(Q:ℝ)) := by
  rw [estimate,← mesh_eq k l p u t]
  exact optimum_eq _ _ _ p _ _ _ _

theorem guarantee (r k : ℕ) (q : 0 < Q) (a : Q ≤ l) (u : 0 < e) (v : e ≤ Q)
    (t : 0 < d) (w : d ≤ Q) (z : b+b ≤ Q) :
    let L := (l:ℝ)/Q
    let ε := (e:ℝ)/Q
    let δ := (d:ℝ)/Q
    let p := (b:ℝ)/Q
    let G := estimate r k Q l e d b
    let D := smallCost r k * factor r k
    G = MG r k L ε δ p ∧ G ≤ Mp r k L ε δ p ∧
    Mp r k L ε δ p ≤ Mlot r k L ε δ p ∧ Mlot r k L ε δ p ≤ Mpub r k L ε δ p ∧
    (Mpub r k L ε δ p:ℝ) ≤ D*G ∧
    ∃ A P, Shared r k L ε δ p A P ∧ p*P ≤ D ∧ (A:ℝ) ≤ D*G ∧
      (p = 0 → Shared r k L ε δ p A 1) := by
  have pq : 0 < (Q:ℝ) := by exact_mod_cast q
  have h : Admissible ((l:ℝ)/Q) ((e:ℝ)/Q) ((d:ℝ)/Q) ((b:ℝ)/Q) := by
    refine ⟨(one_le_div pq).mpr (by exact_mod_cast a),by positivity,
      (div_le_one pq).mpr (by exact_mod_cast v),by positivity,
      (div_le_one pq).mpr (by exact_mod_cast w),by positivity,?_⟩
    rw [div_le_div_iff₀ pq (by norm_num),one_mul,mul_two]
    exact_mod_cast z
  dsimp only
  rw [estimate_eq r k l b q u t]
  exact ⟨rfl,all_dimensions_test r k h (by positivity)⟩

end Channel.Sample
