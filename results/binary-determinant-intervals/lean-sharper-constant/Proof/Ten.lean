import Proof.Golay
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! The two generators for disjoint complementary pairs, including a
direct ten-term polynomial identity. -/
namespace BD.Seq
noncomputable section

lemma from_reverse {n : ℕ} (a b : Word n) (s : ∀ i, disjoint (a i) (b i))
    (h : ∀ (T : Type) [CommRing T] (x : T),
      eval a x * eval (flip a) x + eval b x * eval (flip b) x = (n:T)*x^(n-1)) :
    Golay n := by
  refine ⟨a,b,s,?_⟩
  intro T _ x y u
  have v := h T x
  rw [eval_flip a u,eval_flip b u] at v
  have e : x^(n-1) * y^(n-1) = 1 := by rw [←mul_pow,u,one_pow]
  calc
    _ = (eval a x * (x^(n-1) * eval a y) + eval b x * (x^(n-1) * eval b y)) * y^(n-1) := by
      conv => lhs; rw [← mul_one (eval a x * eval a y + eval b x * eval b y),←e]
      ring
    _ = _ := by rw [v,mul_assoc,e,mul_one]

theorem Golay.two : Golay 2 := by
  refine ⟨![1,0],![0,1],?_,?_⟩
  · unfold disjoint unitSign; decide
  intro T _ x y h
  simp [eval,Fin.sum_univ_succ,h]
  ring

def tenA : Word 10 := ![1,1,-1,1,0,1,0,0,0,0]
def tenB : Word 10 := ![0,0,0,0,-1,0,-1,-1,1,1]

set_option maxHeartbeats 800000 in
theorem Golay.ten : Golay 10 := by
  apply from_reverse tenA tenB
  · unfold disjoint unitSign; decide
  intro T _ x
  have a : flip tenA = ![0,0,0,0,1,0,1,-1,1,1] := by decide
  have b : flip tenB = ![1,1,-1,-1,0,-1,0,0,0,0] := by decide
  rw [a,b]
  norm_num [eval,tenA,tenB,Fin.sum_univ_succ]
  ring

theorem golay_products (i j : ℕ) : Golay (2^i * 10^j) :=
  (Golay.two.pow i).mul (Golay.ten.pow j)

theorem signed_pair {m : ℕ} (h : Golay m) :
    ∃ a b : Word m, (∀ i, unitSign (a i)) ∧ (∀ i, unitSign (b i)) ∧
      ∀ (R : Type) [CommRing R] (z w : R), z*w=1 →
        eval a z * eval a w + eval b z * eval b w = 2*(m:R) := by
  obtain ⟨a,b,t,u⟩ := h
  refine ⟨a+b,a-b,?_,?_,?_⟩
  · intro i
    change unitSign (a i+b i)
    rcases t i with ⟨s,e⟩|⟨e,s⟩ <;> simpa [e] using s
  · intro i
    change unitSign (a i-b i)
    rcases t i with ⟨s,e⟩|⟨e,s⟩ <;> rcases s with g|g <;> norm_num [unitSign,e,g]
  intro R _ z w v
  rw [eval_add,eval_add,eval_sub,eval_sub,←u R z w v]
  ring

end
end BD.Seq
