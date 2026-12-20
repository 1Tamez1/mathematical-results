import Proof.Sparse
import Proof.Recipe

/-! A finite integer search for the largest product 2^i 10^j up to a
given bound. The exponents are bounded by the binary digit count. -/
namespace BD.Seq
open Finset
open scoped Classical

def ProductLength (d : ℕ) := ∃ i j : ℕ, d = 2^i * 10^j

theorem product_basis : BasisPowers ProductLength 10 5 := by
  constructor
  · rintro _ ⟨i,j,rfl⟩; positivity
  · rintro _ _ ⟨i,j,rfl⟩ ⟨a,b,rfl⟩
    exact ⟨i+a,j+b,by rw [pow_add,pow_add]; ring⟩
  · rintro _ ⟨i,j,rfl⟩ k
    exact ⟨i*k,j*k,by rw [mul_pow,pow_mul,pow_mul]⟩
  · exact fun i => ⟨i,0,by simp⟩
  · exact ⟨0,1,by simp⟩
  · decide
  · decide
  · decide

lemma ProductLength.golay {m : ℕ} (a : ProductLength m) : Golay m := by
  obtain ⟨i,j,rfl⟩ := a
  exact (Golay.two.pow i).mul (Golay.ten.pow j)

def proposal (n : ℕ) (u : Fin (digitsNeeded n) × Fin (digitsNeeded n)) : ℕ :=
  let m := 2^u.1.val * 10^u.2.val
  if m ≤ n then m else 0

def best (n : ℕ) : ℕ := univ.sup (proposal n)

variable {n m : ℕ}

lemma le_best (a : ProductLength m) (b : m ≤ n) : m ≤ best n := by
  obtain ⟨i,j,rfl⟩ := a
  have bound (u : ℕ) (h : 2^u ≤ n) : u < digitsNeeded n := by
    by_contra! h'
    exact (digits_gt n).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h').trans h)
  have hi := (Nat.le_mul_of_pos_right (2^i) (by positivity : 0 < 10^j)).trans b
  have hj := (Nat.pow_le_pow_left (by decide : 2 ≤ 10) j).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)).trans b)
  let u : Fin (digitsNeeded n) × Fin (digitsNeeded n) := (⟨i,bound i hi⟩,⟨j,bound j hj⟩)
  have e : proposal n u = 2^i*10^j := if_pos b
  exact e.symm.le.trans (le_sup (f:=proposal n) (mem_univ u))

theorem best_spec (p : 0 < n) :
    ProductLength (best n) ∧ best n ≤ n ∧ n < 2*best n := by
  have u := le_best (product_basis.dyad (Nat.log 2 n)) (Nat.pow_log_le_self _ p.ne')
  have gt := (digits_gt n)
  rw [digitsNeeded,pow_succ'] at gt
  have big := gt.trans_le (Nat.mul_le_mul_left 2 u)
  haveI : NeZero (digitsNeeded n) := ⟨by unfold digitsNeeded; omega⟩
  obtain ⟨v,_,e⟩ := exists_mem_eq_sup univ univ_nonempty (proposal n)
  have hv : best n = proposal n v := e
  refine ⟨?_,?_,big⟩
  · rw [hv,proposal]
    split
    · exact ⟨_,_,rfl⟩
    next t =>
      simp only [proposal,if_neg t] at hv
      omega
  rw [hv,proposal]
  split <;> omega

theorem best_approx (J : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → (n-best n)*2^J ≤ n := by
  obtain ⟨N,p,h⟩ := product_basis.approx (show (0:ℝ) < 1 / 2^J by positivity)
  refine ⟨N,p,?_⟩
  intro n hn
  obtain ⟨m,a,l,u⟩ := h n (by exact_mod_cast hn)
  have le : m ≤ n := by exact_mod_cast l
  have b : (n:ℝ)-m ≤ (m:ℝ)/2^J := by
    simp only [div_eq_mul_inv] at u ⊢
    linarith
  have v := ((le_div_iff₀ (by positivity)).mp b).trans l
  rw [← Nat.cast_sub le] at v
  apply (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (le_best a le) n)).trans
  exact_mod_cast v

end BD.Seq
