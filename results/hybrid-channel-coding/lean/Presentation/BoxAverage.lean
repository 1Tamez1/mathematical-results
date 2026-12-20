import Presentation.BoxBudget

/-! Average over any finite experiment of grid changes. A face costs
its exceptional weight only if it can enter the modified chain map. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

variable {P H : ℕ → Y → Finset Y}

variable {R g : ℕ → ℝ} {β : Y → ℝ}
variable [Fintype Y]

variable {A : Type*} [Fintype A] [Nonempty A]
variable {J K : A → ℕ → Y → Finset Y}

def tickets (S : Cells Y) (J K : A → ℕ → Y → Finset Y) (z : Y) :=
  univ.filter (fun t => Alive S (J t) (K t) z)

def Rare (S : Cells Y) (J K : A → ℕ → Y → Finset Y) (b : Y → ℝ) :=
  ∀ z, ((tickets S J K z).card : ℝ) ≤ Fintype.card A * b z

lemma Rare.cheap {b : Y → ℝ} (e : Rare S J K b) (v : ∀ z, 0 ≤ β z) :
    ∃ t, spent S (J t) (K t) β ≤ ∑ z, β z * b z := by
  obtain ⟨t,_,p⟩ := univ.exists_min_image (fun t => spent S (J t) (K t) β) univ_nonempty
  refine ⟨t,(mul_le_mul_iff_right₀ (card_pos (X:=A))).mp ?_⟩
  calc
    _ = ∑ _s : A, spent S (J t) (K t) β := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ s : A, spent S (J s) (K s) β := sum_le_sum p
    _ ≤ _ := by
      unfold spent
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro z _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (β z),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (e z) (v z)

theorem multiple [Fintype X] [Nonempty X] {b : Y → ℝ}
    (h : ∀ t, Motion S (J t) (K t))
    (e : ∀ t, MeshSize S (J t) (K t) R k) (s : Rare S J K b)
    (degree : Degree S d) (depth : Depth S k)
    (p : Sends S F) (q : Covered S F (price S g β))
    (u : ∀ i, 0 ≤ g i) (ha : 0 ≤ a) (w : Light k g R a) (v : ∀ z, 0 ≤ β z) :
    1 ≤ factor d k * (a + ∑ z, β z * b z) := by
  obtain ⟨t,r⟩ := s.cheap v
  exact ((h t).estimate (e t) degree depth p q u ha w v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl r) (by unfold factor; positivity))

end
end Presentation.Mesh
