import Constants.BiasRay

/-! Disjoint information sets for a Bernoulli perturbation of a prescribed line. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {p : ℕ} [Fact p.Prime] {x : X → ℤ}

def tailLoss (k : ℕ) := 1/√(3*k+1:ℝ) + (4/5:ℝ)^k

theorem tilted_subspace {W : Submodule (ZMod p) (X → ZMod p)}
    (b : ∀ i, Bit (x i)) (dist : Far W m) (dim : finrank (ZMod p) W = d)
    (pd : 0 < d) (pk : 0 < k) (room : 6*k*d ≤ m) :
    tilted x (fun w => ∀ v : W, vec (ZMod p) (vecBit w) ⬝ᵥ v.val = 0) ≤
      (1/(p:ℝ) + tailLoss k)^d := by
  let P (w : X → Bool) := ∀ v : W, vec (ZMod p) (vecBit w) ⬝ᵥ v.val = 0
  have nn : 0 ≤ tilted x P :=
    expect_nonneg fun w _ => mul_nonneg (rho_nn _ _) (flag_nn _)
  have e : tilted x P = ‖(tilted x P:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
  apply le_trans _ ((tensor_bound dist dim pd (by omega) room tailRay tailRay_nn tailRay_le).trans
    (pow_le_pow_left₀ (expect_nonneg fun _ _ => pow_nonneg (tailRay_nn _) _) (tilt_moment k) d))
  rw [e]
  unfold tilted P
  rw [Complex.ofReal_expect]
  simp_rw [Complex.ofReal_mul,fourier_indicator,mul_expect]
  rw [expect_comm]
  apply (norm_avg _).trans
  exact expect_le_expect fun v _ => tilted_product b _

lemma tilted_hit (b : ∀ i, Bit (x i)) (dist : Robust A m) (p : Nat.Primes)
    (hd : d ≤ defect A p) (pd : 0 < d) (pk : 0 < k) (room : 6*k*d ≤ m) :
    tilted x (fun w => vec (PF p) (vecBit w) ∈ rspace (PF p) A) ≤
       (invp p + tailLoss k)^d := by
  rw [defect_ker] at hd
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨W,sub,sz⟩ := subcode hd
  have far : Far W m := fun v hv => dist p v (sub hv)
  apply le_trans _ (tilted_subspace (p:=p.val) (W:=W) b far sz pd pk room)
  apply tilted_le
  intro w hw v
  have hv : over (PF p) A *ᵥ v.val = 0 := sub v.property
  have van : rspace (PF p) A ≤ orth v.val :=
    rows_le.mpr fun i _ => congrFun hv i
  exact van hw


lemma exponential (j : ℕ) (h : 37 ≤ j) :
    1728*((j:ℝ)+1) ≤ (25/16:ℝ)^j := by
  induction j,h using Nat.le_induction with
  | base => norm_num
  | succ j h ih =>
    rw [pow_succ,Nat.cast_succ]
    have l : (37:ℝ) ≤ j := by exact_mod_cast h
    linarith

lemma tail_scale (hn : 65536 ≤ n) : √(n:ℝ)*tailLoss (n/1728) ≤ 26 := by
  let j := n/1728
  have hj : 37 ≤ j := by unfold j;omega
  have hi : n ≤ 1728*j+1727 := by unfold j;omega
  have small : √(n:ℝ)*(1/√(3*j+1:ℝ)) ≤ 25 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    exact_mod_cast (show n ≤ 25^2*(3*j+1) by omega)
  have big : √(n:ℝ)*(4/5:ℝ)^j ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt (by positivity),←pow_mul,mul_comm j 2,pow_mul,one_pow]
    have le : (n:ℝ) ≤ 1728*((j:ℝ)+1) := by exact_mod_cast (show n ≤ 1728*(j+1) by omega)
    apply (mul_le_mul_of_nonneg_right (le.trans (exponential j hj)) (by positivity)).trans
    rw [←mul_pow]
    norm_num
  change √(n:ℝ)*tailLoss j ≤ 26
  unfold tailLoss;rw [mul_add];linarith

end
end BD.Optim.Drive
