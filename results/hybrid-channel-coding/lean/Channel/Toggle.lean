import Channel.TwoMeet

/-! The one-bit changes used to resolve complementary inversions.
Two common bits with one family exclude agreement at only the changed
coordinate with another. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def turn (x : Vertex n) (i : Fin n) : Vertex n := Function.update x i (!(x i))

@[simp] lemma turn_here (x : Vertex n) (i : Fin n) : turn x i i = !(x i) := by
  simp [turn]

lemma turn_else (x : Vertex n) {i j : Fin n} (e : j ≠ i) : turn x i j = x j :=
  Function.update_of_ne e _ _

lemma wt_turn (x : Vertex n) (i : Fin n) :
    wt (turn x i) + (x i).toNat = wt x + (!x i).toNat := by
  unfold wt
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => (x j).toNat) (mem_univ i),
    turn_here]
  have g : (∑ j ∈ univ.erase i, (turn x i j).toNat) =
      ∑ j ∈ univ.erase i, (x j).toNat := by
    exact sum_congr rfl fun j t => by rw [turn_else x (mem_erase.mp t).1]
  rw [g]
  omega

lemma earlier_down {i : Fin n} (a : x i = true) : Earlier (turn x i) x := by
  have t := wt_turn x i
  simp [a] at t
  exact Or.inl (by omega)

lemma sparse {i : Fin n} (a : ∀ j, x j = true → j = i) : wt x ≤ 1 := by
  calc
    _ ≤ ∑ j, if j = i then 1 else 0 := by
      apply sum_le_sum
      intro j _
      cases v : x j
      · simp
      simp [a j v]
    _ = _ := by simp

lemma find_bit (h : 0 < wt x) : ∃ i, x i = true := by
  by_contra! p
  have t : x = (fun _ => false) := by
    funext j
    cases v : x j
    · rfl
    exact (p j v).elim
  simp [wt,t] at h

lemma find_other (i : Fin n) (h : 1 < wt x) : ∃ j, j ≠ i ∧ x j = true := by
  by_contra! p
  exact h.not_ge (sparse (i:=i) fun j a => by_contra fun t => p _ t a)

lemma not_two_flip (x : Vertex n) : ¬ Two x (flip x) := by
  rintro ⟨i,_,_,a,_⟩
  simp [flip] at a

lemma not_two_turn (x : Vertex n) (i : Fin n) : ¬ Two (turn x i) (flip x) := by
  rintro ⟨j,k,t,u,v⟩
  by_cases a : j = i
  · rw [turn_else x (show k ≠ i by omega)] at v
    simp [flip] at v
  rw [turn_else x a] at u
  simp [flip] at u

lemma altered (a : ¬Two x z) : z = flip x ∨ ∃ i, z = flip (turn x i) := by
  by_cases f : ∃ i, x i = z i
  · obtain ⟨i,h⟩ := f
    refine .inr ⟨i,funext fun j => ?_⟩
    by_cases v : j = i
    · simp [v,flip,h]
    have b : z j ≠ x j := fun b => a ⟨j,i,v,b.symm,h⟩
    exact Bool.eq_not_iff.mpr (by rw [turn_else _ v]; exact b)
  push_neg at f
  exact .inl (funext fun i => Bool.eq_not_iff.mpr (Ne.symm (f i)))

lemma Two.ge_two (a : Two x y) : 2 ≤ n := by
  obtain ⟨i,j,h,_⟩ := a
  omega

lemma Two.ge_three {i : Fin n} (a : Two (flip x) (flip (turn x i))) : 3 ≤ n := by
  obtain ⟨j,k,h,b,c⟩ := a
  have u : i ≠ j := by rintro rfl; simp [flip] at b
  have v : i ≠ k := by rintro rfl; simp [flip] at c
  omega

lemma turn_pair {i j : Fin n} (u : x i = false) (v : x j = true) :
    wt (turn (turn x i) j) = wt x := by
  have b : j ≠ i := by rintro rfl; simp [v] at u
  have p := wt_turn x i
  have q := wt_turn (turn x i) j
  simp [u] at p
  simp [turn_else _ b,v] at q
  omega

end
end Channel.Harper
