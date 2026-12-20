import Constants.DuplexCost

/-! Exact Fourier moments for one column with two independent digit scales. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable [NeZero p]

def phaseAt (i k : ℕ) (x : ZMod p) :=
  phase x ^ i * phase (-x)^k

lemma part_sum (p H i j k : ℕ) [NeZero p] :
    (𝔼 x : ZMod p, phaseAt i k x * phaseAt j k ((H:ZMod p)*x)) =
      (flag (i+H*j ≡ k+H*k [MOD p]):ℂ) := by
  have e (x : ZMod p) : phaseAt i k x * phaseAt j k ((H:ZMod p)*x) =
      phase x^(i+H*j) * phase (-x)^(k+H*k) := by
    unfold phaseAt
    rw [←mul_neg,phase_mul x H,phase_mul (-x) H,pow_add,pow_add,←pow_mul,←pow_mul]
    ring
  simp_rw [e]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,phase_class]
  by_cases h : i+H*j ≡ k+H*k [MOD p]
  · rw [if_pos h,flag_of _ h,div_self (by exact_mod_cast NeZero.ne p),Complex.ofReal_one]
  rw [if_neg h,flag_not _ h,zero_div,Complex.ofReal_zero]

lemma ray_at (x : ZMod p) (k : ℕ) :
    (ray x:ℂ)^(2*k) = (∑ i ∈ range (2*k+1), phaseAt i k x * ((2*k).choose i:ℂ))/4^k :=
  ray_even x k

theorem double_moment (p k H : ℕ) [NeZero p] :
    (𝔼 x : ZMod p, ray x^(2*k)*ray ((H:ZMod p)*x)^(2*k)) =
    joint p H (k+H*k) k / (4^k:ℝ)^2 := by
  apply Complex.ofReal_injective
  let c (i : ℕ) := ((2*k).choose i:ℂ)
  have e (x : ZMod p) :
      ((ray x:ℂ)^(2*k)*(ray ((H:ZMod p)*x):ℂ)^(2*k)) =
      (∑ i ∈ range (2*k+1), c i * ∑ j ∈ range (2*k+1),
        c j * (phaseAt i k x * phaseAt j k ((H:ZMod p)*x))) / (4^k:ℂ)^2 := by
    rw [ray_at,ray_at,div_mul_div_comm,←sq,sum_mul]
    congr 1;apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl;intro j _;unfold c;ring
  rw [Complex.ofReal_expect]
  simp_rw [Complex.ofReal_mul,Complex.ofReal_pow,e,←expect_div,expect_sum_comm,
    ←mul_expect,expect_sum_comm,←mul_expect,part_sum]
  unfold joint c;push_cast;rfl

def duo (a H : ℕ) (x : ZMod p) := ray x ^ a * ray ((H:ZMod p)*x) ^ a

lemma duo_nn (a H : ℕ) (x : ZMod p) : 0 ≤ duo a H x :=
  mul_nonneg (pow_nonneg (ray_nn _) _) (pow_nonneg (ray_nn _) _)
lemma duo_le (a H : ℕ) (x : ZMod p) : duo a H x ≤ 1 :=
  mul_le_one₀ (pow_le_one₀ (ray_nn _) (ray_le _)) (pow_nonneg (ray_nn _) _)
    (pow_le_one₀ (ray_nn _) (ray_le _))

def trials := 262144

lemma duo_moment (hn : 10^6 ≤ n) (p : ℕ) [NeZero p] :
    (𝔼 x : ZMod p, duo trials (radius n) x^(n/32)) ≤ bill n p := by
  have e : trials*(n/32) = 2*times n := by unfold trials times;omega
  simp only [duo,mul_pow,←pow_mul,e]
  rw [double_moment]
  exact cost hn (NeZero.pos p) _

end
end BD.Optim.Duplex
