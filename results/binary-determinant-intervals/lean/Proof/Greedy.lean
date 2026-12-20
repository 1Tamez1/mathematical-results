import Proof.TenPowers

/-! Always remove the largest allowed length. The remainder is less
than half the input. Fuel equal to the binary digit count suffices. -/
namespace BD.Seq

def splitStep (g : ℕ → List ℕ) (_ : ℕ) (q : ℕ) :=
  if q = 0 then [] else best q :: g (q-best q)

def decompose (t : ℕ) : ℕ → List ℕ :=
  (List.range t).foldl splitStep (fun _ => [])

def summands (q : ℕ) := decompose (digitsNeeded q) q

lemma decompose_succ (t q : ℕ) :
    decompose (t+1) q = if q = 0 then [] else best q :: decompose t (q-best q) := by
  rw [decompose,List.range_succ,List.foldl_append]
  rfl

lemma decompose_zero (t : ℕ) : decompose t 0 = [] := by
  cases t with
  | zero => rfl
  | succ t => simp [decompose_succ]

variable {q t : ℕ}

lemma fuel (p : 0 < q) (size : q < 2^(t+1)) : q-best q < 2^t := by
  have := (best_spec p).2.2
  rw [pow_succ'] at size
  omega

theorem decompose_spec (size : q < 2^t) :
    (decompose t q).length ≤ q ∧ (decompose t q).sum = q ∧
    (∀ m ∈ decompose t q, ProductLength m) ∧ Pieces q (decompose t q).length := by
  induction t generalizing q with
  | zero =>
    have : q = 0 := by simpa using size
    subst q
    exact ⟨le_rfl,rfl,by simp [decompose_zero],.empty⟩
  | succ t ih =>
    rcases Nat.eq_zero_or_pos q with z|p
    · simp [z,decompose_zero,Pieces.empty]
    obtain ⟨a,b,c⟩ := best_spec p
    obtain ⟨l,e,h,w⟩ := ih (fuel p size)
    rw [decompose_succ,if_neg p.ne',List.length_cons,List.sum_cons,e]
    refine ⟨by omega,by omega,?_,?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl|u
      · exact a
      exact h m u
    simpa only [Nat.sub_add_cancel b] using w.add a.golay

theorem summands_spec (q : ℕ) :
    (summands q).length ≤ q ∧ (summands q).sum = q ∧
    (∀ m ∈ summands q, ProductLength m) ∧ Pieces q (summands q).length :=
  decompose_spec (digits_gt q)

theorem summands_sparse (J : ℕ) :
    ∃ N : ℕ, ∀ q : ℕ, 0 < q → 2^(J*(summands q).length) ≤ 2^(J*N)*q := by
  obtain ⟨N,p,h⟩ := best_approx J
  suffices ∀ t q : ℕ, 0 < q → q < 2^t → 2^(J*(decompose t q).length) ≤ 2^(J*N)*q from
    ⟨N,fun q hq => this _ q hq (digits_gt q)⟩
  intro t
  induction t with
  | zero =>
    intro q hq size
    simp at size
    omega
  | succ t ih =>
    intro q hq size
    have low (i : ℕ) (u : i ≤ N) : 2^(J*i) ≤ 2^(J*N)*q :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left J u)).trans
        (Nat.le_mul_of_pos_right _ hq)
    rcases le_total q N with e|e
    · exact low _ ((decompose_spec size).1.trans e)
    rw [decompose_succ,if_neg hq.ne',List.length_cons]
    rcases Nat.eq_zero_or_pos (q-best q) with z|hr
    · rw [z,decompose_zero,List.length_nil]
      exact low 1 p
    rw [Nat.mul_succ,pow_add]
    apply (Nat.mul_le_mul_right _ (ih _ hr (fuel hq size))).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (h q e)

theorem cost_bound (p : ℕ) :
    ∃ C : ℕ, ∀ q : ℕ, 0 < q → (2^(2*(summands q).length+2))^p ≤ 2^C*q := by
  obtain ⟨N,h⟩ := summands_sparse (2*p)
  refine ⟨2*p+2*p*N,?_⟩
  intro q hq
  rw [←pow_mul,show (2*(summands q).length+2)*p = 2*p+2*p*(summands q).length by ring,
      pow_add,pow_add 2 (2*p) (2*p*N),mul_assoc (2^(2*p)) (2^(2*p*N)) q]
  exact Nat.mul_le_mul_left _ (h q hq)

end BD.Seq
