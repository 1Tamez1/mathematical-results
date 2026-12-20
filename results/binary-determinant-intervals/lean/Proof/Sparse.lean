import Proof.Transmit
import Proof.Density

/-! Any fixed geometric reduction of the remainder can be achieved by
one complementary length beyond a fixed threshold. A power inequality
records the number of summands, with repetitions allowed. -/
namespace BD.Seq
noncomputable section

def Length (m : ℕ) := 0 < m ∧ Golay m

lemma golay_basis : BasisPowers Length 10 5 :=
  ⟨fun h => h.1,fun h g => ⟨Nat.mul_pos h.1 g.1,h.2.mul g.2⟩,
    fun h i => ⟨pow_pos h.1 _,h.2.pow i⟩,fun i => ⟨by positivity,Golay.two.pow i⟩,
    ⟨by decide,Golay.ten⟩,by decide,by decide,by decide⟩

lemma greedy_length (J : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q →
      ∃ r m : ℕ, 0 < m ∧ Golay m ∧ r+m=q ∧ r*2^J ≤ q := by
  obtain ⟨N,p,h⟩ := golay_basis.approx (show (0:ℝ) < 1 / 2^J by positivity)
  refine ⟨N,p,?_⟩
  intro q hq
  obtain ⟨m,⟨mp,g⟩,l,u⟩ := h q (by exact_mod_cast hq)
  have le : m ≤ q := by exact_mod_cast l
  refine ⟨q-m,m,mp,g,by omega,?_⟩
  have b : (q:ℝ)-m ≤ (m:ℝ)/2^J := by
    simp only [div_eq_mul_inv] at u ⊢
    linarith
  have v := ((le_div_iff₀ (by positivity)).mp b).trans l
  rw [← Nat.cast_sub le] at v
  exact_mod_cast v

lemma ones (q : ℕ) : Pieces q q := by
  induction q with
  | zero => exact .empty
  | succ q h => exact h.add Golay.one

theorem sparse_pieces (J : ℕ) :
    ∃ N : ℕ, ∀ q : ℕ, 0 < q → ∃ k : ℕ, Pieces q k ∧ 2^(J*k) ≤ 2^(J*N)*q := by
  obtain ⟨N,p,h⟩ := greedy_length J
  refine ⟨N,?_⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    have low (i : ℕ) (u : i ≤ N) : 2^(J*i) ≤ 2^(J*N)*q :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left J u)).trans
        (Nat.le_mul_of_pos_right _ hq)
    rcases le_total q N with e|e
    · exact ⟨q,ones q,low q e⟩
    obtain ⟨r,m,mp,g,eq,sz⟩ := h q e
    rcases Nat.eq_zero_or_pos r with z|hr
    · have em : m = q := by omega
      exact ⟨1,by simpa [em] using Pieces.empty.add g,low 1 p⟩
    obtain ⟨k,w,b⟩ := ih r (by omega) hr
    refine ⟨k+1,eq ▸ w.add g,?_⟩
    rw [Nat.mul_succ,pow_add]
    apply (Nat.mul_le_mul_right _ b).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ sz

/-- Unconditional supply of power-of-two multiples, for every exponent
parameter. The constant may depend on the parameter. -/
theorem sublinear_exponents (p : ℕ) :
    ∃ C : ℕ, ∀ q : ℕ, 0 < q →
      ∃ t : ℕ, HadamardOrder (2^t*q) ∧ (2^t)^p ≤ 2^C*q := by
  obtain ⟨N,h⟩ := sparse_pieces (2*p)
  refine ⟨2*p+2*p*N,?_⟩
  intro q hq
  haveI : NeZero (4*q) := ⟨by positivity⟩
  obtain ⟨k,w,b⟩ := h q hq
  refine ⟨2*k+2,w.hadamard,?_⟩
  rw [←pow_mul,show (2*k+2)*p = 2*p+2*p*k by ring,pow_add,pow_add 2 (2*p) (2*p*N),
      mul_assoc (2^(2*p)) (2^(2*p*N)) q]
  exact Nat.mul_le_mul_left _ b

end
end BD.Seq
