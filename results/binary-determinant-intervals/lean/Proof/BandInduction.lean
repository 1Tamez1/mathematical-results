import Proof.BandCount

/-! Splitting at the square root of one more than the number of primes
gives a polynomial absolute error and an arbitrarily small relative error. -/
namespace BD.Sieve
open Finset
open scoped Classical
noncomputable section

variable {s : Finset ℕ}

lemma band_budget {S P Q : ℝ} (q : 0 ≤ Q)
    (bound : P^2 ≤ S) (size : Q ≤ S) (a : ℕ) :
    P^(2*(a+10)+40)*Q^(a+10) ≤ S^(2*a+40) := by
  rw [show 2*(a+10)+40 = 2*(a+30) by omega,pow_mul,
    show 2*a+40 = (a+30)+(a+10) by omega,pow_add S]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg P) bound _) (pow_le_pow_left₀ q size _)
    (by positivity) (pow_nonneg (q.trans size) _)

lemma band_count {N : ℕ} (a : ∀ i ∈ s, Nat.Prime i)
    (low : ∀ i ∈ s, i ≤ N.sqrt) (pos : 0 < N) : s.card+1 ≤ N.sqrt := by
  have sub : s ⊆ Ioc 1 N.sqrt := fun i hi => mem_Ioc.mpr ⟨(a i hi).two_le,low i hi⟩
  have t := card_le_card sub
  rw [Nat.card_Ioc] at t
  have := Nat.sqrt_pos.mpr pos
  omega

theorem polynomial_count (s : Finset ℕ) (pr : ∀ i ∈ s, Nat.Prime i)
    (z L a : ℕ) : Control s z L (((s.card:ℝ)+1)^(2*a+40)) a := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases empty : s = ∅
    · subst s
      intro m mp _
      simpa [density] using (raw_error (m:=m) (z:=z) (L:=L) mp).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ L/(m:ℝ)/2^a))
    let N := s.card + 1
    have big : 1 < N := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      unfold N; omega
    let u := s.filter (fun i => i ≤ N.sqrt)
    let v := s.filter (fun i => ¬ i ≤ N.sqrt)
    have us : u ⊆ s := filter_subset _ _
    have vs : v ⊆ s := filter_subset _ _
    have dis : Disjoint v u := (disjoint_filter_filter_neg _ _ _).symm
    have e : v ∪ u = s := by rw [union_comm]; exact filter_union_filter_neg_eq _ _
    have pu : ∀ i ∈ u, Nat.Prime i := fun i hi => pr i (us hi)
    have pv : ∀ i ∈ v, Nat.Prime i := fun i hi => pr i (vs hi)
    have n : 0 < N := by omega
    have cu := band_count pu (N:=N) (fun i hi => (mem_filter.mp hi).2) n
    have cv := card_le_card vs
    have small : u ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨us,?_⟩
      intro bad
      have := Nat.sqrt_lt_self big
      rw [bad] at cu
      unfold N at *
      omega
    have prev := ih u small pu (a+10)
    have co : weight v ≤ 2^9*density v :=
      band_ratio pv (N:=N) (fun i hi => lt_of_not_ge (mem_filter.mp hi).2) n
        (cv.trans (Nat.le_succ _))
    have less : ((u.card:ℝ)+1)^2 ≤ (s.card:ℝ)+1 := by
      rw [sq]
      exact_mod_cast Nat.le_sqrt.mp cu
    have size : (v.card:ℝ)+1 ≤ (s.card:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right cv 1
    intro m mp free
    have fre : ∀ i ∈ v ∪ u, i.Coprime m := e.symm ▸ free
    have h := prev.expand pu pv dis (by positivity) mp fre
    rw [e] at h
    apply h.trans
    apply add_le_add (band_budget (by positivity) less size a)
    have dn := density_nn pu
    have prod : density s = density v*density u := by
      rw [← e]
      exact prod_union dis
    apply (mul_le_mul_of_nonneg_left co (by positivity :
      0 ≤ 2*(L/(m:ℝ)*density u)/2^(a+10))).trans_eq
    rw [prod,pow_add]
    ring

end
end BD.Sieve
