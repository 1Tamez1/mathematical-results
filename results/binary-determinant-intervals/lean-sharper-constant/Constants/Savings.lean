import Constants.Reverse

/-! Remove the normalizing row. Complementing the left factor changes
the sign of the diagonal while leaving the off-diagonal zero. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] {q : ℕ}

def oriented (F : Orthogonal X) : Orthogonal X where
  H i j := F.H i j * F.H F.zero j
  zero := F.zero
  constant i := by simp [F.constant]
  sign i j := by
    rcases F.sign i j with x|x <;> rcases F.sign F.zero j with y|y <;> simp [x,y]
  dot i j := by
    rw [show (∑ r, F.H r i * F.H F.zero i * (F.H r j * F.H F.zero j)) =
        (∑ r, F.H r i * F.H r j) * (F.H F.zero i * F.H F.zero j) from by
          rw [sum_mul];exact sum_congr rfl fun _ _ => by ring,F.dot]
    split
    next h => subst j;rcases F.sign F.zero i with u|u <;> simp [u]
    simp

lemma normalized (F : Orthogonal X) (i : X) : (oriented F).col (oriented F).zero i = 1 := by
  rcases F.sign F.zero i with u|u <;> simp [Orthogonal.col,oriented,u]

lemma col_total (F : Orthogonal X) {i : X} (a : i ≠ F.zero) :
    2 * ∑ r, F.col r i = (Fintype.card X:ℤ) := by
  simp only [mul_sum,F.twice,sum_add_distrib,F.center _ a,sum_const,card_univ,
    nsmul_eq_mul,mul_one,zero_add]

lemma flipped (F : Orthogonal X) (size : Fintype.card X = 4*q)
    (norm : ∀ i, F.col F.zero i = 1) {i j b : X} (hi : i ≠ F.zero) (hj : j ≠ F.zero)
    (hb : b ≠ F.zero) (ne : i ≠ b) :
    (∑ r : {r // r ≠ F.zero}, (1-F.col r.val i) * (F.col r.val j - F.col r.val b)) =
      if i = j then -(q:ℤ) else 0 := by
  have full : (∑ r, (1-F.col r i)*(F.col r j-F.col r b)) =
      if i = j then -(q:ℤ) else 0 := by
    have u := F.gram hi hj
    have v := F.gram hi hb
    rw [if_neg ne,size] at v
    rw [size] at u
    push_cast at u v
    simp only [sub_mul,one_mul,mul_sub,sum_sub_distrib]
    split <;> rename_i h
    · rw [if_pos h] at u
      linarith only [u,v,col_total F hj,col_total F hb]
    rw [if_neg h] at u
    linarith only [u,v,col_total F hj,col_total F hb]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ F.zero] at full
  simpa only [norm,sub_self,zero_mul,zero_add] using full

theorem cheap (F : Orthogonal X) (size : Fintype.card X = 4*q) (pos : 0 < q)
    (norm : ∀ i, F.col F.zero i = 1) :
    Nonempty (Reverse (fun _ : Fin (4*q-2) => q) {r // r ≠ F.zero} Unit) := by
  let R := {x : X // x ≠ F.zero}
  have eq : Fintype.card (Option (Fin (4*q-2))) = Fintype.card R := by
    have m := Fintype.card_subtype_compl (fun x : X => x = F.zero)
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
  refine ⟨⟨of (fun r i => F.col r.val (a i)), of (fun r _ => F.col r.val b),
    of (fun _ _ => 1),of (fun r i => 1-F.col r.val (a i)),fun _ _ => F.bit _ _,
    fun _ _ => F.bit _ _,fun _ _ => one_bit,?_,?_⟩⟩
  · intro r j
    rcases F.bit r.val (a j) with h|h <;> simp [Bit,h]
  intro i j
  have z (i : Fin (4*q-2)) : a i ≠ F.zero := (e (some i)).property
  have h := flipped F size norm (z i) (z j) (show b ≠ F.zero from (e none).property) (neq i)
  by_cases u : i = j <;> simpa only [of_apply,Fintype.sum_unique,mul_one,inj.eq_iff,
    u,↓reduceIte] using h

end
end BD.Optim.Radix
