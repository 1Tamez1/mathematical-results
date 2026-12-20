import Constants.Histogram

/-! Pair the histogram with itself modulo p. Finite orthogonality turns
this integer collision count into an exact even moment. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped ComplexConjugate
variable {p T i j k d : ℕ}

def single (p i : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, b::w => (if i % p = j % p then b else 0)+single p i (j+1) w

def joint (p : ℕ) (w : List ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a::v => a * single p i 0 w + joint p w (i+1) v

def collisions (T p k : ℕ) := joint p (hist T k) 0 (hist T k)

lemma single_stable (v : List ℕ) {q : ℕ} (a : q ≤ p) (b : i < q)
    (e : j+v.length ≤ q) : single p i j v = single q i j v := by
  induction v generalizing j with
  | nil => rfl
  | cons u v ih =>
    rw [List.length_cons] at e
    rw [single,single,ih (by omega),Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt (b.trans_le a),
      Nat.mod_eq_of_lt (by omega : j<p),Nat.mod_eq_of_lt (by omega : j<q)]

lemma joint_stable (w v : List ℕ) {q : ℕ} (a : q ≤ p) (b : w.length ≤ q)
    (e : i+v.length ≤ q) : joint p w i v = joint q w i v := by
  induction v generalizing i with
  | nil => rfl
  | cons u v ih =>
    rw [List.length_cons] at e
    rw [joint,joint,ih (by omega),single_stable _ a (by omega) (by omega)]

lemma collision_limit (pt : 0 < T) {q : ℕ} (a : q ≤ p) (b : k*(T-1)+1 ≤ q) :
    collisions T p k = collisions T q k :=
  joint_stable _ _ a (by rw [hist_length pt];exact b)
    (by rw [hist_length pt,zero_add];exact b)

variable [NeZero p]

lemma single_identity (w : List ℕ) (i j : ℕ) :
    (∑ x : ZMod p, phase x ^ i * (phase (-x)^j * poly w (phase (-x)))) =
      (single p i j w:ℂ)*p := by
  induction w generalizing j with
  | nil => simp [poly,single]
  | cons b w ih =>
    have e (x : ZMod p) :
        phase x ^ i * (phase (-x)^j * poly (b::w) (phase (-x))) =
        (phase x^i * phase (-x)^j)*b +
          phase x^i * (phase (-x)^(j+1)*poly w (phase (-x))) := by
      rw [poly,pow_succ];ring
    simp_rw [e]
    rw [sum_add_distrib,←sum_mul,phase_class,ih,single]
    unfold Nat.ModEq
    split <;> push_cast <;> ring

lemma joint_identity (w v : List ℕ) (i : ℕ) :
    (∑ x : ZMod p, (phase x ^ i * poly v (phase x)) * poly w (phase (-x))) =
      (joint p w i v:ℂ)*p := by
  induction v generalizing i with
  | nil => simp [poly,joint]
  | cons a v ih =>
    have e (x : ZMod p) :
        (phase x^i * poly (a::v) (phase x)) * poly w (phase (-x)) =
        (a:ℂ) * (phase x ^ i * (phase (-x)^0 * poly w (phase (-x)))) +
          (phase x^(i+1)*poly v (phase x))*poly w (phase (-x)) := by
      rw [poly,pow_succ];ring
    simp_rw [e]
    rw [sum_add_distrib,←mul_sum,single_identity,ih,joint]
    push_cast;ring

theorem collision_sum (T k : ℕ) :
    (∑ x : ZMod p, (intervalSum T (phase x))^k * (intervalSum T (phase (-x)))^k) =
      (collisions T p k:ℂ)*p := by
  simpa only [collisions,pow_zero,one_mul,eval_hist] using
    joint_identity (p:=p) (hist T k) (hist T k) 0

end
end BD.Optim.Flex
