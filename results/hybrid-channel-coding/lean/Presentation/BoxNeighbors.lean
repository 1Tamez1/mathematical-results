import Presentation.BoxEncoder

/-! An exceptional vertex can be charged only to cells in a fixed-size
neighborhood. Count this contribution once over the whole target. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {M : ℕ}

variable (A : Encoder n r m k d M)

def strip (d : ℕ) (y : Fin (m+1)) :=
  univ.filter (fun z : PathCell m => Gap d y (atLeft z))

lemma strip_size (d : ℕ) (y : Fin (m+1)) : (strip d y).card ≤ 2*(2*d+1) := by
  let f (z : PathCell m) := (Sum.isLeft z,atLeft z)
  have a : Function.Injective f := by
    rintro (a|a) (b|b) h <;> simp [f,atLeft] at h <;> simp_all
  have b : (strip d y).card ≤ ((univ : Finset Bool) ×ˢ nearSet d y).card := by
    refine card_le_card_of_injOn f (fun x u => ?_) a.injOn
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩⟩
  rw [card_product,card_univ,Fintype.card_bool] at b
  exact b.trans (Nat.mul_le_mul_left _ (nearSet_bound _ _))

def neighborhood (d : ℕ) (x : Point m k) :=
  univ.filter (fun z : Box m k => Close d x (left z))

lemma neighborhood_size (d : ℕ) (x : Point m k) :
    (neighborhood d x).card ≤ (2*(2*d+1))^k := by
  induction k with
  | zero =>
    have t : neighborhood d x ⊆ {()} := by
      rintro ⟨⟩ _
      exact mem_singleton_self _
    rw [pow_zero]
    exact (card_le_card t).trans_eq (card_singleton _)
  | succ k ih =>
    rcases x with ⟨a,b⟩
    have e : neighborhood (m:=m) (k:=k+1) d (a,b) =
        neighborhood d a ×ˢ strip d b := by
      ext ⟨y,z⟩
      change _ ↔ (y,z) ∈ neighborhood d a ×ˢ strip d b
      rw [mem_product]
      simp only [neighborhood,strip,mem_filter,mem_univ,true_and]
      rfl
    rw [e,card_product,pow_succ]
    exact Nat.mul_le_mul (ih a) (strip_size _ _)

def mult (k : ℕ) := (2*(2*k+1))^k

lemma Encoder.cost (V : Finset (Box m k)) :
    ∑ y ∈ V, (A.related y).card ≤ A.bad.card * mult k := by
  calc
    _ = ∑ x ∈ A.bad, (V.filter (fun y => A.incident y x)).card := by
      simp only [related,card_filter,sum_comm (s:=V)]
    _ ≤ ∑ _x ∈ A.bad, mult k := by
      apply sum_le_sum
      intro x _
      refine (card_le_card ?_).trans (neighborhood_size k (A.send x))
      exact fun _ u => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩
    _ = _ := by simp

end
end Presentation.Mesh
