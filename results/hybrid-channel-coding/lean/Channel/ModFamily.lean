import Channel.ModLower

/-! Uniform finite coins for a scalar modulus code. The same exceptional
sets certify every noise value. Size refers only to the sent alphabet. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r M P : ℕ} {ω : ℝ → ℝ} {ε δ p : ℝ}

def Family (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (M P : ℕ) :=
  0 < P ∧ ∃ (F : Fin P → Code r M ω) (E : Fin P → Set (Vec r)),
    (∀ i, MeasurableSet (E i)) ∧ (∀ i x, Cube x → x ∉ E i → (F i).Good ε δ x) ∧
    ∀ x, Cube x → hits E x ≤ p * P

def Short (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∃ P, Family r ω ε δ p M P ∧ p * P ≤ (r:ℝ)+3

lemma Family.worst (a : Family r ω ε δ p M P) : Worst r ω ε δ p M := by
  obtain ⟨v,F,E,b,g,q⟩ := a
  intro ν prior
  haveI := prior.1
  haveI : Nonempty (Fin P) := ⟨⟨0,v⟩⟩
  obtain ⟨i,u⟩ := select_set (μ:=ν) (p:=p) b
    (prior.2.mono fun x hx => by rw [Fintype.card_fin]; exact q x hx)
  exact ⟨F i,E i,b i,u,g i⟩

lemma Short.worst (a : Short r ω ε δ p M) : Worst r ω ε δ p M :=
  a.choose_spec.1.worst

lemma flat_shared (s : Shape ω) (g : Shared r 1 1 ε δ p M P) :
    Family r ω ε δ p M P := by
  obtain ⟨u,F,E,b,v,e,h⟩ := g
  exact ⟨u,fun i => convert (F i) (b i) (flat_control s _),E,v,e,h⟩

lemma flat_short (s : Shape ω) (g : AllPoints r 1 1 ε δ M) (q : 0 ≤ p) (e : p ≤ 1) :
    Short r ω ε δ p M :=
  ⟨1,flat_shared s (g.shared q),by simpa using e.trans (by linarith [Nat.cast_nonneg (α:=ℝ) r] : (1:ℝ) ≤ r+3)⟩

lemma diagonal_spacing {K L Y : ℝ} (k : 1 ≤ K) (q : 0 < p) (e : p ≤ 1)
    (u : 0 ≤ Y) (fit : Y^1 ≤ L^1 * p) :
    ∃ S : ℕ, 0 < S ∧ K ≤ p*(S:ℝ) ∧ (S:ℝ)*Y ≤ 2*K*L ∧ p*(S:ℝ) ≤ K+1 := by
  rw [pow_one,pow_one] at fit
  have l : 0 ≤ L := nonneg_of_mul_nonneg_left (u.trans fit) q
  let S := ⌈K/p⌉₊
  have kp := zero_lt_one.trans_le k
  have low : K ≤ p*(S:ℝ) := (div_le_iff₀' q).mp (Nat.le_ceil _)
  have high : p*(S:ℝ) ≤ K+1 := by
    have a := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ K/p)) q
    rw [mul_add,mul_div_cancel₀ _ q.ne',mul_one] at a
    exact a.le.trans (add_le_add_left e K)
  refine ⟨S,Nat.ceil_pos.mpr (by positivity),low,?_,high⟩
  calc
    _ ≤ S * (L*p) := mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _)
    _ = p*S*L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) l

end
end Channel.Modulus
