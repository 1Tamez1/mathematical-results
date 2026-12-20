import Presentation.Horner

/-! A normalized sign matrix provides a binary factor. The extra column
cancels the rank-one term in the binary Gram matrix. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

structure Orthogonal (X : Type) [Fintype X] where
  H : X → X → ℤ
  zero : X
  constant : ∀ i, H i zero = 1
  sign : ∀ i j, H i j = 1 ∨ H i j = -1
  dot : ∀ i j, ∑ r, H r i * H r j = if i = j then (Fintype.card X : ℤ) else 0

variable {X Y : Type} [Fintype X] [Fintype Y]

def Orthogonal.combine (F : Orthogonal X) (G : Orthogonal Y) : Orthogonal (X × Y) where
  H i j := F.H i.1 j.1 * G.H i.2 j.2
  zero := (F.zero,G.zero)
  constant i := by simp [F.constant,G.constant]
  sign i j := by
    rcases F.sign i.1 j.1 with h|h <;> rcases G.sign i.2 j.2 with g|g <;> simp [h,g]
  dot := by
    rintro ⟨i,j⟩ ⟨u,v⟩
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ x, F.H x i * F.H x u) * (∑ y, G.H y j * G.H y v) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by
        rw [F.dot,G.dot]
        by_cases f : i = u <;> by_cases g : j = v <;> simp [f,g]

def startSign : Orthogonal Unit where
  H _ _ := 1
  zero := ()
  constant _ := rfl
  sign _ _ := Or.inl rfl
  dot _ _ := by simp

def pairSign : Orthogonal Bool where
  H i j := if i && j then -1 else 1
  zero := false
  constant _ := by simp
  sign i j := by split <;> simp
  dot i j := by cases i <;> cases j <;> norm_num

def Orthogonal.col (F : Orthogonal X) (r i : X) : ℤ := if F.H r i = 1 then 1 else 0

lemma Orthogonal.bit (F : Orthogonal X) (r i : X) : Bit (F.col r i) := by
  unfold col
  split <;> first | exact one_bit | exact zero_bit

lemma Orthogonal.twice (F : Orthogonal X) (r i : X) : 2*F.col r i = F.H r i + 1 := by
  rcases F.sign r i with x|x <;> simp [col,x]

lemma Orthogonal.center (F : Orthogonal X) (i : X) (ne : i ≠ F.zero) :
    ∑ r, F.H r i = 0 := by
  simpa [F.constant,ne] using F.dot i F.zero

lemma Orthogonal.gram (F : Orthogonal X) {i j : X} (a : i ≠ F.zero) (b : j ≠ F.zero) :
    4 * (∑ r, F.col r i * F.col r j) =
      (if i = j then (Fintype.card X : ℤ) else 0) + Fintype.card X := by
  calc
    _ = ∑ r, (F.H r i*F.H r j + F.H r i + F.H r j + 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      have t := congrArg₂ (· * ·) (F.twice r i) (F.twice r j)
      linarith only [t]
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,F.dot,F.center _ a,F.center _ b]
      simp

lemma Orthogonal.factor {q : ℕ} (F : Orthogonal X) (size : Fintype.card X = 4*q)
    (pos : 0 < q) :
    Nonempty (Factor (fun _ : Fin (4*q-2) => q) X Unit) := by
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
  refine ⟨⟨of (fun r i => F.col r (a i)), of (fun r _ => F.col r b), of (fun _ _ => 1),
    fun _ _ => F.bit _ _,fun _ _ => F.bit _ _,fun _ _ => one_bit,?_⟩⟩
  intro i j
  simp only [of_apply,Fintype.sum_unique,mul_one,mul_sub,sum_sub_distrib]
  have z (i : Fin (4*q-2)) : a i ≠ F.zero := (e (some i)).property
  have u := F.gram (z i) (z j)
  have v := F.gram (z i) (show b ≠ F.zero from (e none).property)
  rw [if_neg (neq i),size] at v
  rw [size,inj.eq_iff] at u
  push_cast at u v
  by_cases w : i = j
  · rw [if_pos w] at u ⊢
    linarith only [u,v]
  rw [if_neg w] at u ⊢
  linarith only [u,v]

def paleyEntry (i j : Fin 12) : ℤ :=
  if i.val = 0 ∨ j.val = 0 then 1
  else if (i.val + 11 - j.val) % 11 ∈ ([1,3,4,5,9] : List ℕ) then 1 else -1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma paley_dot (i j : Fin 12) :
    ∑ r, paleyEntry r i * paleyEntry r j = if i = j then (12:ℤ) else 0 := by
  revert i j
  decide

def paley : Orthogonal (Fin 12) where
  H := paleyEntry
  zero := 0
  constant i := by simp [paleyEntry]
  sign i j := by unfold paleyEntry; split_ifs <;> simp
  dot i j := by by_cases h : i = j <;> simpa [h] using paley_dot i j

def Order (n : ℕ) := ∃ (X : Type) (_ : Fintype X), Fintype.card X = n ∧ Nonempty (Orthogonal X)

lemma Order.mul {n m : ℕ} (a : Order n) (b : Order m) : Order (n*m) := by
  obtain ⟨R,f,t,⟨F⟩⟩ := a
  obtain ⟨S,h,v,⟨G⟩⟩ := b
  exact ⟨R × S,inferInstance,by rw [Fintype.card_prod,t,v],⟨F.combine G⟩⟩

lemma Order.pow {n : ℕ} (a : Order n) (k : ℕ) : Order (n^k) := by
  induction k with
  | zero => exact ⟨Unit,inferInstance,by simp,⟨startSign⟩⟩
  | succ k h =>
    rw [pow_succ]
    exact h.mul a

theorem tensor_order (r s : ℕ) : Order (2^r * 12^s) :=
  ((show Order 2 from ⟨Bool,inferInstance,by simp,⟨pairSign⟩⟩).pow r).mul
    ((show Order 12 from ⟨Fin 12,inferInstance,by simp,⟨paley⟩⟩).pow s)

end
end Presentation.DetRange

