import Proof.Generators

/-! A covering chain of tensor products with small multiplicative steps.
The order selected by a finite maximum also has the required density. -/
namespace BD
open Real Filter
open scoped Classical Topology
noncomputable section

variable {a b q : ℕ} {S ε : ℝ}

variable {P : ℕ → Prop} {g p : ℕ}

lemma cover_chain (B : BasisPowers P g p) (ha : P a) (hb : P b) (near : (b:ℝ) ≤ (1+ε)*a)
    (k : ℕ) (hq : P q) (lo : ((q*a^k:ℕ):ℝ) ≤ S) (hi : S < ((q*b^k:ℕ):ℝ)) :
    ∃ d : ℕ, P d ∧ (d:ℝ) ≤ S ∧ S ≤ (1+ε)*d := by
  induction k generalizing q with
  | zero =>
    simp only [pow_zero,mul_one] at lo hi
    exact (hi.not_ge lo).elim
  | succ k ih =>
    by_cases h : S < ((q*b*a^k:ℕ):ℝ)
    · refine ⟨_,B.mul hq (B.pow ha _),lo,h.le.trans ?_⟩
      push_cast
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left near
        (by positivity : 0 ≤ (q:ℝ)*a^k)]
    exact ih (B.mul hq hb) (le_of_not_gt h) (by rwa [mul_assoc,←pow_succ'])

lemma double_cover (c : ℝ) (hc : 0 < c) (hs : c ≤ S) :
    ∃ i : ℕ, 2^i*c ≤ S ∧ S < 2^i*c*2 := by
  have hex : ∃ k : ℕ, S < 2^k*c := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (S/c) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,(div_lt_iff₀ hc).mp hk⟩
  let k := Nat.find hex
  have h : S < 2^k*c := Nat.find_spec hex
  cases eq : k with
  | zero => rw [eq,pow_zero,one_mul] at h; exact (h.not_ge hs).elim
  | succ i =>
    have l : i < Nat.find hex := by change i < k; omega
    have low : ¬ S < 2^i*c := Nat.find_min hex l
    exact ⟨i,le_of_not_gt low,by rw [eq,pow_succ] at h; linarith⟩

theorem BasisPowers.approx (B : BasisPowers P g p) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ S : ℝ, N ≤ S →
      ∃ d : ℕ, P d ∧ (d:ℝ) ≤ S ∧ S ≤ (1+ε)*d := by
  obtain ⟨a,b,ha,hb,ab,near⟩ := close_generators B hε
  have pa : 0 < (a:ℝ) := by exact_mod_cast B.positive ha
  have gt : 1 < (b:ℝ)/a := (one_lt_div pa).mpr (by exact_mod_cast ab)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 2 gt
  rw [div_pow,lt_div_iff₀ (by positivity)] at hk
  refine ⟨a^k,pow_pos (B.positive ha) _,?_⟩
  intro S hs
  rw [Nat.cast_pow] at hs
  obtain ⟨i,l,u⟩ := double_cover _ (by positivity : 0 < (a:ℝ)^k) hs
  apply cover_chain B ha hb near k (B.dyad i)
  · push_cast; exact l
  push_cast
  apply lt_of_lt_of_le u
  linarith only [mul_le_mul_of_nonneg_left hk.le (show 0 ≤ (2:ℝ)^i by positivity)]

lemma tensor_basis : BasisPowers Generated 12 3 :=
  ⟨fun h => h.pos,fun h b => h.mul b,fun h => h.pow,dyadic,by simpa using dozen 1,
    Nat.prime_three,by decide,by decide⟩

theorem tensor_approx (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ S : ℝ, N ≤ S →
      ∃ d : ℕ, Generated d ∧ (d:ℝ) ≤ S ∧ S ≤ (1+ε)*d :=
  tensor_basis.approx hε

def largest (S : ℝ) := Nat.findGreatest Generated ⌊S⌋₊

lemma largest_spec (hs : 1 ≤ S) :
    Generated (largest S) ∧ (largest S:ℝ) ≤ S ∧
      ∀ d : ℕ, Generated d → (d:ℝ) ≤ S → d ≤ largest S := by
  have one : 1 ≤ ⌊S⌋₊ := Nat.le_floor (by simpa using hs)
  have gen : Generated 1 := by simpa using dyadic 0
  exact ⟨Nat.findGreatest_spec one gen,
    (Nat.le_floor_iff (by linarith : 0 ≤ S)).mp (Nat.findGreatest_le _),
    fun _ g h => Nat.le_findGreatest (Nat.le_floor h) g⟩

/-- Density of the generated Hadamard orders, for a real cutoff. -/
theorem tensor_density : Tendsto (fun S : ℝ => (largest S:ℝ)/S) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,p,ap⟩ := tensor_approx (show 0 < ε/2 by positivity)
  filter_upwards [eventually_ge_atTop (N:ℝ)] with S hS
  have one : 1 ≤ S := le_trans (by exact_mod_cast p : (1:ℝ) ≤ N) hS
  have pos : 0 < S := by linarith
  obtain ⟨d,g,lo,hi⟩ := ap S hS
  obtain ⟨_,ub,lb⟩ := largest_spec one
  have bot : (d:ℝ) ≤ largest S := by exact_mod_cast lb d g lo
  change dist ((largest S:ℝ)/S) 1 < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ pos,sub_lt_iff_lt_add,
    div_lt_iff₀ pos]
  constructor <;> nlinarith

end
end BD
