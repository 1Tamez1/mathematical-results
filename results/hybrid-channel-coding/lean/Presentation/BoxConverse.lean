import Presentation.BoxNeighbors

/-! Explicit finite converse for arbitrary digital symbols and a regular
analog channel over lattice points. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {M : ℕ}

variable (A : Encoder n r m k d M)

def rate (n r d i : ℕ) := (i+2:ℝ)^r * width n d ^ (r-i)

lemma rate_nonneg (n r d i : ℕ) : 0 ≤ rate n r d i :=
  mul_nonneg (by positivity) (pow_nonneg (width_pos _ _).le _)

def standard (n r d M i : ℕ) := M * rate n r d i

def Encoder.localCharge (z : Box m k) :=
  (A.related z).card * rate n r 0 ((grid m k).dim z)

def sparseCost (n r k B i : ℕ) := (B * mult k:ℕ) * rate n r 0 i

lemma bill_sum (S : Finset ι) (v : ι → Point n r) (d : ℕ) (p : i ≤ r) :
    avg (i+1) (fun s => ∑ j ∈ S, payment d i (v j) s) ≤
      S.card * rate n r d i := by
  rw [avg_sum (i+1) S (fun j => payment d i (v j))]
  exact (sum_le_sum (s:=S) (fun j _ => payment_avg d p (v j))).trans_eq
    (by simp [rate])

lemma Encoder.covered (p : k ≤ r) :
    Covered (grid m k) (induced A.send) (price (grid m k) (standard n r d M) A.localCharge) := by
  intro z
  let i := (grid m k).dim z
  have e : i ≤ r := (grid_depth m k z).trans p
  obtain ⟨c,u⟩ := A.paid z
  refine u.trans ?_
  have t := bill_sum univ c d e
  rw [card_univ,Fintype.card_fin] at t
  refine le_trans (avg_add (i+1) (fun s => ∑ j, payment d i (c j) s)
      (fun s => ∑ x ∈ A.related z, payment 0 i x s)).le ?_
  exact add_le_add t (bill_sum (A.related z) id 0 e)

lemma Encoder.by_degree :
    ByDegree (grid m k) A.localCharge (sparseCost n r k A.bad.card) := by
  intro i
  let W := univ.filter (fun z => (grid m k).dim z = i)
  calc
    _ = ∑ z ∈ W, (A.related z).card * rate n r 0 i := by
      exact sum_congr rfl fun z h => by rw [← (mem_filter.mp h).2]; rfl
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.cost W) (rate_nonneg _ _ _ _)

theorem Encoder.converse {R : ℕ → ℕ} {u : ℕ} (p : k ≤ r)
    (scale : Scales R u) (hu : 0 < u) :
    1 ≤ factor (2*k) k * (uniformCost k (standard n r d M) R +
      errorCost m k (sparseCost n r k A.bad.card) R) :=
  overlap_bound scale hu (induced_sends A.send) (A.covered p)
    (fun _ => mul_nonneg (by positivity) (rate_nonneg _ _ _ _))
    (fun _ => mul_nonneg (by positivity) (rate_nonneg _ _ _ _)) A.by_degree

end
end Presentation.Mesh
