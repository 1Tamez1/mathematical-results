import Proof.TensorChoice

/-! Drop the dyadic orders 1, 2 and 4. In units of four rows
of the Hadamard matrix this just drops a possible last unit radix. -/
namespace BD.Tensor
open Presentation.DetRange

variable {n k r : ℕ}

lemma decreasing (p : r < 2^k) : (chunks k r).Pairwise (· > ·) := by
  induction k generalizing r with
  | zero => simp [chunks]
  | succ k ih =>
    rw [pow_succ] at p
    rw [chunks_succ]
    split
    next u => exact ih u
    next u =>
      have q : r-2^k < 2^k := by omega
      refine List.pairwise_cons.mpr ⟨?_,ih q⟩
      intro j hj
      have l := List.le_sum_of_mem hj
      rw [(chunks_spec k _ q).2.1] at l
      exact l.trans_lt q

lemma trim {L : List ℕ} (a : Powers L k) (s : L.Pairwise (· > ·)) :
    let T := L.filter (fun q => 2 ≤ q)
    T.sum ≤ L.sum ∧ L.sum ≤ T.sum+1 ∧ cost T ≤ cost L ∧ volume T = volume L := by
  induction L with
  | nil => exact ⟨le_rfl,by simp,le_rfl,rfl⟩
  | cons d L ih =>
    have t : Powers L k := fun i hi => a i (by simp [hi])
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp s
    by_cases h : 2 ≤ d
    · obtain ⟨lo,hi,c,v⟩ := ih t sorted
      simp only [List.filter_cons,decide_eq_true h,↓reduceIte,List.sum_cons]
      refine ⟨Nat.add_le_add_left lo _,?_,Nat.add_le_add_left c _,?_⟩
      · omega
      exact congrArg (fun z => d^(4*d-2)*z) v
    obtain ⟨⟨i,e⟩,_⟩ := a d (by simp)
    have pd : 0 < d := e ▸ (by positivity : 0 < 2^i)
    have ed : d = 1 := by omega
    have empty : L = [] := by
      by_contra ne
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ne
      have := less _ hj
      obtain ⟨⟨l,rfl⟩,_⟩ := t _ hj
      have : 0 < (2:ℕ)^l := by positivity
      omega
    simp [ed,empty,cost,volume]

lemma bounds (n : ℕ) :
    (tail n).sum ≤ rest n ∧ rest n ≤ (tail n).sum+1 ∧
    cost (tail n) ≤ cost (chunks (digitsNeeded (rest n)) (rest n)) ∧
    volume (tail n) = volume (chunks (digitsNeeded (rest n)) (rest n)) := by
  have p := digits_gt (rest n)
  obtain ⟨a,s,_⟩ := chunks_spec _ _ p
  obtain ⟨lo,hi,c,v⟩ := trim a (decreasing p)
  rw [s] at lo hi
  exact ⟨lo,hi,c,v⟩

lemma tail_member (h : 2 ≤ capacity n) {q : ℕ} (p : q ∈ tail n) :
    (∃ i : ℕ, q = 2^i) ∧ 2 ≤ q ∧ q ≤ first n := by
  obtain ⟨b,t⟩ := List.mem_filter.mp p
  obtain ⟨a,s,_⟩ := chunks_spec _ _ (digits_gt (rest n))
  obtain ⟨⟨i,e⟩,_⟩ := a q b
  have l := List.le_sum_of_mem b
  rw [s] at l
  have v : Generated (4*q) := (show Generated 4 from dyadic 2).mul (by rw [e]; exact dyadic i)
  exact ⟨⟨i,e⟩,of_decide_eq_true t,maximum h (l.trans (Nat.sub_le _ _)) v⟩

theorem dyadic_tail (h : 2 ≤ capacity n) :
    (tail n).Pairwise (· > ·) ∧
    (∀ q ∈ tail n, 8 ≤ 4*q ∧ ∃ i : ℕ, 4*q = 2^i) ∧
    4*(tail n).sum ≤ cutoff n-largestOrder n ∧
    cutoff n-largestOrder n < 4*(tail n).sum+8 := by
  obtain ⟨lo,hi,_⟩ := bounds n
  have := cut_remainder h
  refine ⟨List.Pairwise.filter _ (decreasing (digits_gt (rest n))),?_,by omega,by omega⟩
  intro q hq
  obtain ⟨⟨i,rfl⟩,two,_⟩ := tail_member h hq
  exact ⟨by omega,2+i,by rw [pow_add]; rfl⟩

end BD.Tensor
