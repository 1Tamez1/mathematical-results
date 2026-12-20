import Channel.BoxNorm

/-! Theorem 3 in cubical form. The exact finite cutoff is the edge length
of the target. The paper's larger cutoff and the version with no cutoff
follow by monotonicity of the error sum. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r m k b : ℕ} {F : Box n r → Box m k → Bit}
variable {g D : ℕ → ℝ} {β : Box m k → ℝ} {R d : ℕ → ℕ}

lemma chain_of_graded (grad : ∀ a y, F a y ≠ 0 → (grid n r).dim a = (grid m k).dim y)
    (comm : ∀ a, act (grid m k).up (F a) = edgeSum F a)
    (odd : ∀ a ∈ (grid n r).base, ∑ y ∈ (grid m k).base, F a y = 1) :
    Chain F := by
  refine ⟨comm,fun a => ?_⟩
  rw [baseBit]
  split
  · exact odd a (by assumption)
  next h =>
    apply sum_eq_zero
    intro y hy
    by_contra v
    exact h (vertex_iff.mpr ((grad a y v).trans (vertex_iff.mp hy)))

theorem unavoidable (c : Chain F) :
    ∃ y, 1 ≤ ((↑(2*k : ℕ) : ℝ)+1)^k *
      boxNorm n r ((grid m k).dim y) (fun a => F a y) := by
  obtain ⟨y,h⟩ := c.sends.overlap ((grid_depth m k).below _) (grid_degree m k)
  exact ⟨y,h.trans (mul_le_mul_of_nonneg_left (mass_le_boxNorm _ _) (by positivity))⟩

def Bounds (F : Box n r → Box m k → Bit) (g : ℕ → ℝ) (β : Box m k → ℝ) : Prop :=
  ∀ y, boxNorm n r ((grid m k).dim y) (fun a => F a y) ≤ g ((grid m k).dim y) + β y

theorem finite_overlap (c : Chain F) (e : Bounds F g β)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (p : ByDegree (grid m k) β D)
    (sc : Scales R b) (pb : 0 < b) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k g R + errorCost m k D R) :=
  overlap_bound sc pb c.sends (fun y => (mass_le_boxNorm _ _).trans (e y)) hg hb p

def dyadic (k : ℕ) (d : ℕ → ℕ) (i : ℕ) := 2 ^ d (min i k)

lemma dyadic_scales (k : ℕ) (hd : Monotone d) (d0 : d 0 = 0) :
    Scales (dyadic k d) (2 ^ d k) := by
  refine ⟨by simp [dyadic,d0],fun _ => by unfold dyadic; positivity,?_,?_,?_⟩
  · exact fun _ _ h => Nat.pow_le_pow_right (by decide) (hd (min_le_min_right _ h))
  · exact fun i => pow_dvd_pow _ (hd (min_le_min_right _ (Nat.le_succ i)))
  exact fun i => pow_dvd_pow _ (hd (min_le_right i k))

def errors (k : ℕ) (D : ℕ → ℝ) (R : ℕ → ℕ) (maxSide : ℝ) :=
  D 0 + ∑ j ∈ range k, if (R (j+1) : ℝ) ≤ maxSide then
    D (j+1) / (R (j+1) : ℝ)^(j+1) else 0

def allErrors (k : ℕ) (D : ℕ → ℝ) (R : ℕ → ℕ) :=
  D 0 + ∑ j ∈ range k, D (j+1) / (R (j+1) : ℝ)^(j+1)

lemma errors_le_all (hD : ∀ i, 0 ≤ D i) (t : ℝ) :
    errors k D R t ≤ allErrors k D R := by
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  split
  · exact le_rfl
  exact div_nonneg (hD _) (by positivity)

lemma exact_cutoff (hD : ∀ i, 0 ≤ D i) {T : ℝ} (hm : (m:ℝ) ≤ T) :
    errorCost m k D R ≤ errors k D R (4*k*T) := by
  rw [errorCost,sum_range_succ',errors,add_comm]
  refine add_le_add (by simp [discount]) (sum_le_sum fun j hj => ?_)
  rw [discount]
  have h : (0:ℝ) ≤ T := (Nat.cast_nonneg _).trans hm
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := mem_range.mp hj; omega)
  split
  · rw [mul_zero]
    split
    · exact div_nonneg (hD _) (by positivity)
    exact le_rfl
  next v =>
    have u : R (j+1) ≤ m := by omega
    have q : (R (j+1):ℝ) ≤ 4*k*T := calc
      _ ≤ (m : ℝ) := by exact_mod_cast u
      _ ≤ T := hm
      _ ≤ 4*k*T := le_mul_of_one_le_left h (by linarith)
    rw [if_pos q,div_eq_mul_inv]

lemma budget_nonneg (hb : ∀ z, 0 ≤ β z) (p : ByDegree (grid m k) β D) (i : ℕ) :
    0 ≤ D i := (sum_nonneg fun z _ => hb z).trans (p i)

/-- Theorem 3, with dyadic exponents extended constantly after k. The
source has n+1 vertices on each axis. A target support in a translated
box of m grid steps fits the indicated side T. -/
theorem theorem_three (c : Chain F) (e : Bounds F g β)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (p : ByDegree (grid m k) β D)
    (hd : Monotone d) (d0 : d 0 = 0) {T : ℝ} (hm : (m:ℝ) ≤ T) :
    1 ≤ Presentation.Mesh.factor (2*k) k *
      (uniformCost k g (dyadic k d) + errors k D (dyadic k d) (4*k*T)) := by
  refine (finite_overlap c e hg hb p (dyadic_scales k hd d0) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (exact_cutoff (budget_nonneg hb p) hm))
    (by unfold Presentation.Mesh.factor; positivity)

theorem no_cutoff (c : Chain F) (e : Bounds F g β)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (p : ByDegree (grid m k) β D)
    (hd : Monotone d) (d0 : d 0 = 0) :
    1 ≤ Presentation.Mesh.factor (2*k) k *
      (uniformCost k g (dyadic k d) + allErrors k D (dyadic k d)) := by
  refine (theorem_three c e hg hb p hd d0 (T:=(m:ℝ)) le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (errors_le_all (budget_nonneg hb p) _))
    (by unfold Presentation.Mesh.factor; positivity)

end
end Channel.Overlap

