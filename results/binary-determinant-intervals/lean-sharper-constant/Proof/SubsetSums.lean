import Proof.Prescribed

/-! The auxiliary total can equivalently be enforced by equality
of specified subset sums. There is no prescribed common sum here. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def EqualSubsets (q bound : ℕ) :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (S : Finset X) (T : Y → Finset X) (m : X → ℤ) (s : X),
    Fintype.card X ≤ bound ∧ Fintype.card Y < bound ∧
    (∀ i, 0 < m i) ∧ m s = 1 ∧ (∑ i, m i) = (q:ℤ) ∧
    ∀ (R : Type) [CommRing R] (z : X → R),
       (∀ i, ∑ j ∈ T i, z j = ∑ j ∈ S, z j) ↔ z = z s • (fun j => (m j:R))

variable {q k n : ℕ}

theorem PositiveSystem.subsets (h : PositiveSystem q n) : EqualSubsets q n := by
  obtain ⟨X,Y,a,b,A,m,s,c,d,u,v,w,p,l⟩ := h
  let r (j : X) : ℤ := if ∀ i, Bit (A i j) then 0 else 1
  let t (i : Y) (j : X) : ℤ := A i j + r j
  have br (j : X) : Bit (r j) := by
    unfold r
    split <;> first | exact zero_bit | exact one_bit
  have bt (i : Y) (j : X) : Bit (t i j) := by
    unfold t r
    split
    next z => simpa using z i
    next z =>
      have e := (p j).resolve_left z i
      unfold Bit at *
      omega
  let S := univ.filter (fun j => r j = 1)
  let T (i : Y) := univ.filter (fun j => t i j = 1)
  refine ⟨X,Y,a,b,S,T,m,s,c,d,u,v,w,?_⟩
  intro R inst z
  have action (i : Y) :
      (A.map (Int.castRingHom R) *ᵥ z) i = (∑ j ∈ T i, z j) - ∑ j ∈ S, z j := by
    unfold T S
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have val : A i j = t i j - r j := by simp [t]
    change (A i j:R)*z j = _
    rw [val,Int.cast_sub,sub_mul]
    rcases br j with hr|hr <;> rcases bt i j with ht|ht <;> simp [hr,ht]
  rw [← l R z,funext_iff]
  exact forall_congr' (fun i => by rw [action,Pi.zero_apply,sub_eq_zero])

theorem equal_subsets (L : List ℕ) (valid : Valid L k)
    (budget : cost L + 3 + 2*k ≤ n) (lo : 0 < q) (hi : q < 32 * volume L) :
    EqualSubsets q (n+49) := (prescribed_sum L valid budget lo hi).subsets

end
end BD

