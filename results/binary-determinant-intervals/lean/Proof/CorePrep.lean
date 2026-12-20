import Proof.CoreShift

/-! Arrange coprimality before adjusting a new diagonal. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {A : Matrix X X ℤ} {s : Finset X} {i j : X}
  {t L k l : ℕ}

structure Room (A : Matrix X X ℤ) (s : Finset X) (t L : ℕ) : Prop where
  bound : ∀ i j, |A i j| ≤ t
  inner : ∀ i j, i ∉ s ∨ j ∉ s → |A i j| + L ≤ t

lemma Room.weaken (h : Room A s t L) (i : X) : Room A (insert i s) t L := by
  refine ⟨h.bound,fun a b e => h.inner a b ?_⟩
  exact e.imp (fun v u => v (mem_insert_of_mem u)) (fun v u => v (mem_insert_of_mem u))

lemma Room.move (h : Room A s t L) (hi : i ∈ s) (hj : j ∈ s)
    (room : |A i j|+L ≤ t) {v : ℤ} (small : |v| ≤ L) :
    Room (shift A i j v) s t L := by
  constructor
  · intro a b
    by_cases q : a ≠ i ∨ b ≠ j
    · rw [shift_else _ _ _ _ q]
      exact h.bound _ _
    push_neg at q
    obtain ⟨rfl,rfl⟩ := q
    rw [shift_here]
    exact (abs_add_le _ _).trans (by omega)
  intro a b e
  have ne : a ≠ i ∨ b ≠ j :=
    e.imp (fun ha eq => ha (eq.symm ▸ hi)) (fun hb eq => hb (eq.symm ▸ hj))
  rw [shift_else _ _ _ _ ne]
  exact h.inner _ _ e

lemma Room.pair (h : Room A s t L) (hi : i ∉ s) (hj : j ∈ s)
    {v w : ℤ} (sv : |v| ≤ L) (sw : |w| ≤ L) :
    let C := shift (shift A i j v) j i w
    Room C (insert i s) t L ∧ |C i i|+L ≤ t := by
  have ne : i ≠ j := by rintro rfl; contradiction
  have a := mem_insert_self i s
  have b : j ∈ insert i s := mem_insert_of_mem hj
  have u := (h.weaken i).move a b (h.inner _ _ (Or.inl hi)) sv
  dsimp only
  constructor
  · apply u.move b a _ sw
    rw [shift_else _ _ _ _ (Or.inl ne.symm)]
    exact h.inner _ _ (Or.inr hi)
  rw [shift_else _ _ _ _ (Or.inl ne),shift_else _ _ _ _ (Or.inr ne)]
  exact h.inner _ _ (Or.inl hi)

variable [Fintype X]

omit [Fintype X] in
lemma stage_empty (A : Matrix X X ℤ) : stage A ∅ = 1 := by
  ext i j
  simp [stage,pick,Pi.single_apply,one_apply,eq_comm]

lemma stage_univ (A : Matrix X X ℤ) : stage A univ = A := by
  ext i
  rw [active _ (mem_univ i)]

def Leading (A : Matrix X X ℤ) (s : Finset X) :=
  (stage A s).det ≠ 0 ∧
  (s = ∅ ∨ ∃ j ∈ s, (stage A (s.erase j)).det.natAbs.Coprime (stage A s).det.natAbs)

lemma Room.primes {b : ℕ} (room : Room A s t L) (cap : t ≤ 2^k)
    (dim : Fintype.card X ≤ 2^b) :
    (stage A s).det.natAbs.primeFactors.card ≤ (b+k)*Fintype.card X := by
  have bound (i j : X) : |stage A s i j| ≤ ((2^k:ℕ):ℤ) := by
    by_cases h : i ∈ s
    · rw [active _ h]
      exact (room.bound i j).trans (by exact_mod_cast cap)
    rw [spare _ h]
    simpa using digit_bound (bit_pick i j) k
  apply prime_count
  apply (det_box _ bound).trans
  let n := Fintype.card X
  change n.factorial * (2^k)^n ≤ 2^((b+k)*n)
  rw [←pow_mul,Nat.add_mul,pow_add,pow_mul 2 b]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left dim n))

theorem prep (room : Room A s t L) (lead : Leading A s) (hi : i ∉ s)
    (hl : 2 ≤ l) (card : (stage A s).det.natAbs.primeFactors.card+1 ≤ 2^l)
    (long : 2^Sieve.searchBits l ≤ L) :
    ∃ B, Room B (insert i s) t L ∧ |B i i| + L ≤ t ∧ |A.det| ≤ |B.det| ∧
      (stage B s).det = (stage A s).det ∧
      (stage B (insert i s)).det.natAbs.Coprime (stage B s).det.natAbs := by
  obtain ⟨nz,rfl|⟨j,hj,h⟩⟩ := lead
  · refine ⟨A,room.weaken i,room.inner _ _ (Or.inl hi),le_rfl,rfl,?_⟩
    rw [stage_empty,det_one]
    exact Nat.coprime_one_right _
  obtain ⟨v,sv,xv,cx⟩ := choose_shift nz h hl card long A i j
    ((stage A s).updateRow j (A i)).det
  let B := shift A i j v
  have eq : stage B s = stage A s := shift_out hi _ _ _
  have rem : stage B (s.erase j) = stage A (s.erase j) :=
    shift_out (fun e => hi (mem_erase.mp e).2) _ _ _
  have dx : ((stage B s).updateRow j (B i)).det.natAbs.Coprime (stage B s).det.natAbs := by
    rw [first_neighbor hi A j v,eq]
    exact cx
  have h' : (-(stage B (s.erase j)).det).natAbs.Coprime (stage B s).det.natAbs := by
    rw [Int.natAbs_neg,rem,eq]; exact h
  obtain ⟨w,sw,xw,cy⟩ := choose_shift (by rw [eq]; exact nz) h' hl (by rwa [eq]) long B j i
    ((stage B s).updateRow i (pick j)).det
  obtain ⟨p,q⟩ := first_stable hi hj B w
  refine ⟨shift B j i w,(room.pair hi hj sv sw).1,(room.pair hi hj sv sw).2,
    xv.trans xw,p.trans (congrArg Matrix.det eq),?_⟩
  rw [advance]
  apply crossing_coprime (j:=j) (y:=pick j)
  · rw [q,p]; exact dx
  rw [second_neighbor hi hj,p]
  exact cy

end
end BD.Core
