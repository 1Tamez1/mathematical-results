import Channel.Blend

/-! Any known nonnegative shift of the packed tail can be removed from
an integer polynomial evaluation. One additional bit per low digit
specifies the outgoing carry, including the final one. -/
namespace Channel.Evaluation
open Finset
open scoped Classical
noncomputable section

variable {B s i m n d : ℕ}

def digit (B m i : ℕ) := m / B^i % B
def carry (B m d i : ℕ) : Bool := decide (B^i ≤ m%B^i + d%B^i)
def carries (B s m d : ℕ) : Fin s → Bool := fun i => carry B m d (i.val+1)

def sample (B s m t : ℕ) := ∑ i ∈ range s, digit B m i * t^i

lemma step (B m i : ℕ) : digit B m i + B*(m/B^(i+1)) = m/B^i := by
  rw [digit,pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

lemma divide_sum (b : 0 < B) (m d i : ℕ) :
    (m+d)/B^i = m/B^i + d/B^i + Blend.bit (carry B m d i) := by
  rw [Nat.add_div (pow_pos b _)]
  by_cases q : B^i ≤ m%B^i + d%B^i <;> simp [q,carry,Blend.bit]

lemma digit_change (b : 0 < B) (m d i : ℕ) :
    digit B (m+d) i + B * Blend.bit (carry B m d (i+1)) =
      digit B m i + digit B d i + Blend.bit (carry B m d i) := by
  have t := step B (m+d) i
  rw [divide_sum b,divide_sum b,mul_add,mul_add] at t
  have := step B m i
  have := step B d i
  omega

lemma incoming (g : carries B s m d = carries B s n d) (u : i ≤ s) :
    carry B m d i = carry B n d i := by
  cases i with
  | zero => simp [carry,Nat.mod_one]
  | succ i => exact congrFun g ⟨i,u⟩

lemma cancel (b : 0 < B) (g : carries B s m d = carries B s n d) (t : ℕ)
    (e : sample B s (m+d) t = sample B s (n+d) t) :
    sample B s m t = sample B s n t := by
  have v : sample B s (m+d) t + sample B s n t =
      sample B s (n+d) t + sample B s m t := by
    rw [sample,sample,sample,sample,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have q := mem_range.mp hi
    have w := digit_change b m d i
    rw [incoming g (show i+1 ≤ s from q),incoming g q.le] at w
    rw [← add_mul,← add_mul]
    exact congrArg (· * t^i) (by have := digit_change b n d i; omega)
  rw [e] at v
  exact (Nat.add_left_cancel v).symm

lemma number (m n : ℕ) (g : m/B^s = n/B^s) (e : ∀ i < s, digit B m i = digit B n i) :
    m = n := by
  induction s with
  | zero => simpa using g
  | succ s ih =>
    apply ih
    · rw [← step B m s,← step B n s,e _ (by omega),g]
    exact fun i u => e i (by omega)

end
end Channel.Evaluation
