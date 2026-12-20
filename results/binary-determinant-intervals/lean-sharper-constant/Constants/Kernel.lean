import Constants.Binomial
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Even moments of the binary characteristic function, by finite
orthogonality. There is no analytic limiting approximation. -/
namespace BD.Optim
open Real Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
variable {p : ℕ} [NeZero p]

def phase (x : ZMod p) := ZMod.stdAddChar x

lemma phase_add (x y : ZMod p) : phase (x+y) = phase x * phase y :=
  AddChar.map_add_eq_mul _ _ _
@[simp] lemma phase_zero : phase (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _
@[simp] lemma phase_norm (x : ZMod p) : ‖phase x‖ = 1 := by
  rw [phase,ZMod.stdAddChar_apply]; simp

lemma phase_sum {I : Type} [Fintype I] (v : I → ZMod p) :
    phase (∑ i, v i) = ∏ i, phase (v i) := by
  suffices ∀ S : Finset I, phase (∑ i ∈ S, v i) = ∏ i ∈ S, phase (v i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem orthogonal_sum {G : Type} [Fintype G] [AddCommGroup G]
    (f : G → ZMod p) (add : ∀ a b, f (a+b) = f a + f b) :
    ∑ i, phase (f i) = if ∀ i, f i = 0 then (Fintype.card G:ℂ) else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨j,hj⟩ := not_forall.mp h
    have ne : phase (f j) ≠ 1 := by
      rw [← phase_zero (p:=p)]
      exact ZMod.injective_stdAddChar.ne hj
    have eq : phase (f j) * (∑ i, phase (f i)) = 1 * (∑ i, phase (f i)) := by
      rw [mul_sum,one_mul]
      exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i => by
        change phase (f j) * phase (f i) = phase (f (j+i))
        rw [add,phase_add]
    exact (mul_eq_mul_right_iff.mp eq).resolve_left ne

lemma phase_mul (x : ZMod p) (i : ℕ) : phase ((i:ZMod p)*x) = phase x ^ i := by
  rw [←nsmul_eq_mul]; exact AddChar.map_nsmul_eq_pow _ _ _

lemma phase_class (i k : ℕ) :
    ∑ x : ZMod p, (phase x ^ i * phase (-x) ^ k) = if i ≡ k [MOD p] then (p:ℂ) else 0 := by
  let f (x : ZMod p) := ((i:ZMod p) - k)*x
  have eq (x : ZMod p) : phase x ^ i * phase (-x) ^ k = phase (f x) := by
    rw [←phase_mul,←phase_mul,←phase_add]
    unfold f; congr 1; ring
  simp_rw [eq]
  rw [orthogonal_sum f (by intros; unfold f; ring),ZMod.card]
  have iff : (∀ x, f x = 0) ↔ i ≡ k [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => sub_eq_zero.mp (by simpa [f] using h 1),by intro e x; simp [f,e]⟩
  simp only [iff]

def ray (x : ZMod p) := ‖(1 + phase x)/2‖
lemma ray_nn (x : ZMod p) : 0 ≤ ray x := norm_nonneg _
lemma ray_le (x : ZMod p) : ray x ≤ 1 := by
  rw [ray,norm_div]
  have t := norm_add_le (1:ℂ) (phase x)
  rw [norm_one,phase_norm] at t
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith

lemma ray_square (x : ZMod p) :
    (ray x : ℂ)^2 = (1+phase x)^2 * phase (-x) / 4 := by
  have id : phase x * phase (-x) = 1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  have c : conj (phase x) = phase (-x) := by
    apply mul_left_cancel₀ (show phase x ≠ 0 by intro h; rw [h,zero_mul] at id; exact zero_ne_one id)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,id]; norm_num
  rw [←Complex.ofReal_pow,ray,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_div₀,map_add,
    map_one,map_ofNat,c]
  linear_combination -(1+phase x)/4 * id

lemma ray_even (x : ZMod p) (k : ℕ) :
    (ray x:ℂ)^(2*k) = (∑ i ∈ range (2*k+1),
      (phase x ^ i * phase (-x)^k)*((2*k).choose i:ℂ)) /4^k := by
  rw [pow_mul,ray_square,div_pow,mul_pow,←pow_mul,add_comm (1:ℂ),add_pow,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one]; ring

theorem ray_bound (k : ℕ) :
    (𝔼 x : ZMod p, ray x ^ (2*k)) ≤ 1/(p:ℝ) + 1/√(3*k+1:ℝ) := by
  have pp := NeZero.pos p
  apply le_trans _ (binomial_residues pp k)
  apply le_of_eq
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ray_even]
  rw [←sum_div,sum_comm]
  simp_rw [←sum_mul,phase_class]
  unfold centeredClass
  rw [sum_filter]
  simp_rw [ite_mul,zero_mul,←mul_ite_zero,←mul_sum]
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne'
  field_simp

end
end BD.Optim
