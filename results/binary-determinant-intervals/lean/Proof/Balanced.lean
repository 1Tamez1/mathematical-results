import Proof.Digits

/-! The two auxiliary families in the Schur construction are bounded
column by column. This property survives concatenation and relabeling. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X Y Z I J Y' Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype Y'] [Fintype Z'] {q : I → ℕ} {q' : J → ℕ}

def Balanced (F : Factor q Y Z) :=
  ∀ i, mass (F.U.col i) + mass ((F.A - F.B * F.U).col i) = 2*(q i:ℤ)+1

lemma Balanced.reindex {F : Factor q Y Z} (h : Balanced F) (e : J ≃ I) :
    Balanced (F.reindex e) := fun j => h (e j)

lemma Balanced.append {F : Factor q Y Z} {G : Factor q' Y' Z'} (h : Balanced F)
    (g : Balanced G) : Balanced (F.append G) := by
  rintro (i|i)
  · simpa [mass,Factor.append,Fintype.sum_sum_type,mul_apply] using h i
  simpa [mass,Factor.append,Fintype.sum_sum_type,mul_apply] using g i

lemma bit_dist {a b : ℤ} (ha : Bit a) (hb : Bit b) :
    |a-b| = a*a + b*b - 2*(a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

lemma column_dist {q : ℕ} (H : Orthogonal X) (size : Fintype.card X = 4*q)
    {i j : X} (a : i ≠ H.zero) (b : j ≠ H.zero) (ne : i ≠ j) :
    (∑ r, |H.col r i - H.col r j|) = 2*(q:ℤ) := by
  simp_rw [bit_dist (H.bit _ i) (H.bit _ j)]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum]
  have u := H.gram a a
  have v := H.gram b b
  have w := H.gram a b
  simp [size,ne] at u v w
  linarith

theorem balanced_block {q : ℕ} (H : Orthogonal X) (size : Fintype.card X = 4*q)
    (pos : 0 < q) :
    ∃ F : Factor (fun _ : Fin (4*q-2) => q) X Unit, Balanced F := by
  let R := {x : X // x ≠ H.zero}
  have eq : Fintype.card (Option (Fin (4*q-2))) = Fintype.card R := by
    have m := Fintype.card_subtype_compl (fun x : X => x = H.zero)
    change Fintype.card R = _ at m
    rw [m,Fintype.card_subtype_eq,Fintype.card_option,Fintype.card_fin,size]
    omega
  let e := Fintype.equivOfCardEq eq
  let a (i : Fin (4*q-2)) : X := (e (some i)).val
  let b : X := (e none).val
  have neq (i : Fin (4*q-2)) : a i ≠ b := by
    intro w
    have t : some i = none := e.injective (Subtype.ext w)
    contradiction
  have inj : Function.Injective a := fun _ _ h => Option.some.inj (e.injective (Subtype.ext h))
  have z (i : Fin (4*q-2)) : a i ≠ H.zero := (e (some i)).property
  have w : b ≠ H.zero := (e none).property
  refine ⟨⟨of (fun r i => H.col r (a i)), of (fun r _ => H.col r b), of (fun _ _ => 1),
    fun _ _ => H.bit _ _,fun _ _ => H.bit _ _,fun _ _ => one_bit,?_⟩,?_⟩
  · intro i j
    simp only [of_apply,Fintype.sum_unique,mul_one,mul_sub,sum_sub_distrib]
    have u := H.gram (z i) (z j)
    have v := H.gram (z i) w
    rw [if_neg (neq i),size] at v
    rw [size,inj.eq_iff] at u
    push_cast at u v
    by_cases h : i = j
    · rw [if_pos h] at u ⊢
      linarith only [u,v]
    rw [if_neg h] at u ⊢
    linarith only [u,v]
  intro i
  simp [mass,mul_apply,column_dist H size (z i) w (neq i),add_comm]

end
end BD
