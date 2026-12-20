import Constants.Half

/-! Exact integer tariffs for finite alphabets. The small-prime part
may be checked just by division, powers and addition. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

def possible (i : ℕ) : Bool := decide (i = 2 ∨ (3 ≤ i ∧ i % 2 = 1))
def excess (T d i : ℕ) : ℕ := if possible i then hits T i ^ d - 1 else 0

def subtotal (T d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal T d i + excess T d i

def bill (T d : ℕ) := subtotal T d T

lemma subtotal_sum (T d u : ℕ) : subtotal T d u = ∑ i ∈ range u, excess T d i := by
  induction u with
  | zero => simp [subtotal]
  | succ u ih => rw [subtotal,ih,sum_range_succ]

lemma possible_prime (p : Nat.Primes) : possible p.val := by
  simp only [possible,decide_eq_true_eq]
  have := p.property.two_le
  have := p.property.eq_two_or_odd
  omega

lemma sum_hits (S : Finset Nat.Primes) (T d : ℕ) :
    ∑ p ∈ S, hits T p.val ^ d ≤ S.card + bill T d := by
  let f (i : ℕ) := if i < T then excess T d i else 0
  have u (p : Nat.Primes) : hits T p.val ^ d ≤ 1 + f p.val := by
    by_cases h : p.val < T
    · simp only [f,h,if_true,excess,possible_prime]
      omega
    have low := p.property.two_le
    simp [f,h,hits,Nat.div_eq_of_lt (by omega : T-1 < p.val)]
  apply (sum_le_sum (s:=S) (fun p _ => u p)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  apply Nat.add_le_add_left
  rw [←sum_image (s:=S) (f:=f) Subtype.val_injective.injOn,bill,subtotal_sum]
  have eq : ∑ i ∈ S.image Subtype.val, f i =
      ∑ i ∈ (S.image Subtype.val).filter (· < T), excess T d i := by rw [sum_filter]
  rw [eq]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi;exact mem_range.mpr (mem_filter.mp hi).2
  intros;omega

def Allowed (N T d a : ℕ) := 50*(N+2*bill T d) ≤ a*T^d

lemma Allowed.weaken {a : ℕ} (h : Allowed n T d a) (l : u ≤ n) : Allowed u T d a := by
  unfold Allowed at *;omega

lemma Allowed.chance {a : ℕ} [NeZero T]
    (h : Allowed n T d a) (S : Finset Nat.Primes) (size : 2*S.card ≤ n) :
    ∑ p ∈ S, risk T p.val ^ d ≤ (a:ℝ)/100 := by
  have r : 100*(∑ p ∈ S, hits T p.val ^ d) ≤ a*T^d := by
    have := sum_hits S T d
    unfold Allowed at h;omega
  unfold risk
  simp only [div_pow,←Finset.sum_div]
  have pos : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  rw [div_le_div_iff₀ (pow_pos pos _) (by norm_num),mul_comm]
  exact_mod_cast r

lemma Allowed.high {a : ℕ} [NeZero T]
    (h : Allowed n T d a) (S : Finset Nat.Primes) (size : 2*S.card ≤ n) (l : d ≤ e) :
    ∑ p ∈ S, risk T p.val ^ e ≤ (a:ℝ)/100 := by
  apply le_trans _ (h.chance _ size)
  exact sum_le_sum fun p _ => pow_le_pow_of_le_one (risk_nonneg _ _) (risk_le p) l

end
end BD.Optim.Flex
