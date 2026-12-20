import Proof.PrimeBand

/-! Inclusion-exclusion for a second group of primes, with an error
estimate already available for the first group at every coprime modulus. -/
namespace BD.Sieve
open Finset
open scoped Classical
noncomputable section

def Control (u : Finset ℕ) (z L : ℕ) (E : ℝ) (a : ℕ) :=
  ∀ m : ℕ, 0 < m → (∀ i ∈ u, i.Coprime m) →
    |((hits u m z L).card:ℝ) - L/(m:ℝ)*density u| ≤ E+L/(m:ℝ)*density u/2^a

variable {a m z L j : ℕ} {u s : Finset ℕ} {E : ℝ}

lemma density_nn (p : ∀ i ∈ u, Nat.Prime i) : 0 ≤ density u :=
  (by positivity : 0 ≤ 1/((u.card:ℝ)+1)).trans (density_range p).1

lemma Control.relax (h : Control u z L E a) (p : ∀ i ∈ u, Nat.Prime i)
    (b : j ≤ a) : Control u z L E j := by
  intro m pos free
  exact (h m pos free).trans (add_le_add le_rfl (div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) (density_nn p)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) b)))

lemma Control.start (h : Control u z L E 0) (p : ∀ i ∈ u, Nat.Prime i)
    (r : ∀ i ∈ s, Nat.Prime i) (dis : Disjoint s u) (ep : 0 ≤ E)
    (pos : 0 < m) (free : ∀ i ∈ s ∪ u, i.Coprime m) :
    |((hits (s ∪ u) m z L).card:ℝ) - L/(m:ℝ)*density (s ∪ u)| ≤
      E+2*(L/(m:ℝ)*density u)*weight s := by
  have sub : hits (s ∪ u) m z L ⊆ hits u m z L := by
    intro x h
    obtain ⟨hl,hd,a⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl,hd,fun i hi => a i (mem_union_right _ hi)⟩
  have bound := (abs_le.mp (h m pos (fun i hi => free i (mem_union_right _ hi)))).2
  rw [pow_zero,div_one] at bound
  have r1 : ((hits (s ∪ u) m z L).card:ℝ) ≤ (hits u m z L).card := by exact_mod_cast card_le_card sub
  have union : density (s ∪ u) = density s*density u := prod_union dis
  have t := mul_nonneg (by positivity : 0 ≤ L/(m:ℝ)) (density_nn p)
  have w := le_mul_of_one_le_right t (weight_range r).1
  have low := mul_nonneg t (density_nn r)
  have hi := mul_le_of_le_one_right t (density_range r).2
  rw [union,abs_le]
  constructor <;> linarith only [bound,r1,low,hi,w,t,ep,
    Nat.cast_nonneg (α:=ℝ) (hits (s ∪ u) m z L).card]

lemma Control.expand (h : Control u z L E j) (p : ∀ i ∈ u, Nat.Prime i)
    (r : ∀ i ∈ s, Nat.Prime i) (dis : Disjoint s u) (ep : 0 ≤ E)
    (pos : 0 < m) (free : ∀ i ∈ s ∪ u, i.Coprime m) :
    |((hits (s ∪ u) m z L).card:ℝ) - L/(m:ℝ)*density (s ∪ u)| ≤
      E*((s.card:ℝ)+1)^j+2*(L/(m:ℝ)*density u)/2^j*weight s := by
  induction s using Finset.induction_on generalizing m j with
  | empty =>
    rw [empty_union] at free ⊢
    simp only [card_empty,Nat.cast_zero,zero_add,one_pow,mul_one,weight,prod_empty]
    apply (h _ pos free).trans
    have d := density_nn p
    have t : 0 ≤ L/(m:ℝ)*density u/2^j := by positivity
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]
  | @insert b s ne ih =>
    cases j with
    | zero =>
      simpa only [pow_zero,div_one,mul_one] using h.start p r dis ep pos free
    | succ j =>
      have pb := r b (mem_insert_self _ _)
      have rs : ∀ i ∈ s, Nat.Prime i := fun i hi => r i (mem_insert_of_mem hi)
      obtain ⟨nb, ds⟩ := disjoint_insert_left.mp dis
      have bn : b ∉ s ∪ u := by simp [nb,ne]
      rw [insert_union] at free ⊢
      have co := free b (mem_insert_self _ _)
      have fs : ∀ i ∈ s ∪ u, i.Coprime m := fun i h => free i (mem_insert_of_mem h)
      have fc : ∀ i ∈ s ∪ u, i.Coprime (b*m) := by
        intro i hi
        have nt : i ≠ b := by rintro rfl; contradiction
        have pi : i.Prime := (mem_union.mp hi).elim (rs i) (p i)
        exact ((Nat.coprime_primes pi pb).mpr nt).mul_right (fs i hi)
      have bp : (0:ℝ) < b := by exact_mod_cast pb.pos
      have mp : (0:ℝ) < m := by exact_mod_cast pos
      have diff : ((hits (insert b (s ∪ u)) m z L).card:ℝ) =
          (hits (s ∪ u) m z L).card - (hits (s ∪ u) (b*m) z L).card := by
        apply eq_sub_iff_add_eq.mpr
        exact_mod_cast remove_prime (s:=s ∪ u) (z:=z) (L:=L) co
      have du : density (insert b (s ∪ u)) = (1-1/(b:ℝ))*density (s ∪ u) := prod_insert bn
      have ws : weight (insert b s) = (1+2/(b:ℝ))*weight s := prod_insert ne
      have eq : ((hits (insert b (s ∪ u)) m z L).card:ℝ) - L/(m:ℝ)*density (insert b (s ∪ u)) =
          ((hits (s ∪ u) m z L).card - L/(m:ℝ)*density (s ∪ u)) -
          ((hits (s ∪ u) (b*m) z L).card - L/((b*m:ℕ):ℝ)*density (s ∪ u)) := by
        rw [diff,du,Nat.cast_mul]
        field_simp
        ring
      rw [eq,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,ws]
      apply (abs_sub _ _).trans
      apply (add_le_add (ih h rs ds pos fs) (ih (h.relax p (Nat.le_succ j)) rs ds
          (Nat.mul_pos pb.pos pos) fc)).trans
      have e : 2*(L/(m:ℝ)*density u)/2^(j+1)*weight s +
          2*(L/((b*m:ℕ):ℝ)*density u)/2^j*weight s =
          2*(L/(m:ℝ)*density u)/2^(j+1)*((1+2/(b:ℝ))*weight s) := by
        rw [Nat.cast_mul,pow_succ]
        field_simp
      linarith only [e,mul_le_mul_of_nonneg_left (allowance s.card j) ep]

end
end BD.Sieve
