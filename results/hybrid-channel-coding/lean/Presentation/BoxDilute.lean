import Presentation.BoxWeight

/-! Separate a uniform allowance for each dimension from one budget
for surviving exceptional charges. Multiplicity applies only to the former. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

variable {P H : ℕ → Y → Finset Y}

variable {R g : ℕ → ℝ} {β : Y → ℝ}

def Alive (S : Cells Y) (P H : ℕ → Y → Finset Y) (z : Y) : Prop :=
  (∃ y, z ∈ P (S.dim z) y) ∨ ∃ y, z ∈ H (S.dim z+1) y

def price (S : Cells Y) (g : ℕ → ℝ) (β : Y → ℝ) (z : Y) := g (S.dim z) + β z

structure MeshSize (S : Cells Y) (P H : ℕ → Y → Finset Y) (R : ℕ → ℝ) (k : ℕ) :
    Prop extends Steps S P H where
  proj : ∀ y, ((P (S.dim y) y).card : ℝ) ≤ R (S.dim y+1)^(k-S.dim y)
  swept : ∀ y, 0 < S.dim y →
    ((H (S.dim y) y).card : ℝ) ≤ k * R (S.dim y)^(k+1-S.dim y)

def Light (k : ℕ) (g R : ℕ → ℝ) (a : ℝ) :=
  ∀ i, i ≤ k → g i * R (i+1)^(k-i) ≤ a

variable [Fintype Y]

def spent (S : Cells Y) (P H : ℕ → Y → Finset Y) (β : Y → ℝ) :=
  ∑ z, if Alive S P H z then β z else 0

lemma spent_nonneg (S : Cells Y) (P H : ℕ → Y → Finset Y) (v : ∀ z, 0 ≤ β z) :
    0 ≤ spent S P H β :=
  sum_nonneg fun z _ => ite_nonneg (v z) le_rfl

lemma spend_bound {T : Finset Y} (p : ∀ z ∈ T, Alive S P H z)
    (v : ∀ z, 0 ≤ β z) : ∑ z ∈ T, β z ≤ spent S P H β := by
  calc
    _ = ∑ z ∈ T, if Alive S P H z then β z else 0 :=
      sum_congr rfl fun z u => (if_pos (p z u)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) fun z _ _ =>
      ite_nonneg (v z) le_rfl

lemma MeshSize.projection (e : MeshSize S P H R k) (t : Depth S k)
    (u : ∀ i, 0 ≤ g i) (w : Light k g R a) (v : ∀ z, 0 ≤ β z) (y : Y) :
    (∑ z ∈ P (S.dim y) y, price S g β z) ≤ a + spent S P H β := by
  unfold price
  rw [sum_add_distrib]
  refine add_le_add ?_ (spend_bound (fun z p => Or.inl ⟨y,by rw [e.same p]; exact p⟩) v)
  calc
    _ = ∑ _z ∈ P (S.dim y) y, g (S.dim y) := sum_congr rfl fun _ p => by rw [e.same p]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (e.proj y) (u _)).trans (w _ (t y))

lemma MeshSize.sweep (e : MeshSize S P H R k) (t : Depth S k)
    (u : ∀ i, 0 ≤ g i) (ha : 0 ≤ a) (w : Light k g R a) (v : ∀ z, 0 ≤ β z) (y : Y) :
    (∑ z ∈ H (S.dim y) y, price S g β z) ≤ k*a + spent S P H β := by
  unfold price
  rw [sum_add_distrib]
  refine add_le_add ?_ (spend_bound (fun z p => Or.inr ⟨y,by rw [e.one p]; exact p⟩) v)
  by_cases d : S.dim y = 0
  · have f : H (S.dim y) y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z a
      have := e.one a
      omega
    rw [f,sum_empty]
    positivity
  calc
    _ = ∑ _z ∈ H (S.dim y) y, g (S.dim y-1) := by
      apply sum_congr rfl
      intro z p
      rw [← e.one p,Nat.add_sub_cancel]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (e.swept y (by omega)) (u _)).trans ?_
      rw [mul_assoc,mul_comm (_ ^ _)]
      have b := t y
      have m := w (S.dim y-1) (by omega)
      rw [show S.dim y-1+1 = S.dim y by omega,show k-(S.dim y-1) = k+1-S.dim y by omega] at m
      exact mul_le_mul_of_nonneg_left m (by positivity)

end
end Presentation.Mesh
