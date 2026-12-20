import Constants.DuplexRay
import Constants.DriveBound

/-! A two-scale column avoids the old lattice at every divisor prime
when the sum of the reciprocal primes has been reduced. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}

abbrev seed (X : Type) := Seeds X trials × Seeds X trials

def fused (H : ℕ) (u v : X → ℤ) := u + (H:ℤ) • v
def line (n : ℕ) (w : seed X) := fused (radius n) (signal w.1) (signal w.2)

variable [Fact p.Prime]

lemma line_ray (x : X → ZMod p) (a H : ℕ) :
    ‖𝔼 w : Seeds X a × Seeds X a, phase (vec (ZMod p) (fused H (signal w.1) (signal w.2)) ⬝ᵥ x)‖ =
      ∏ i, duo a H (x i) := by
  let y := (↑H:ZMod p) • x
  have e (w : Seeds X a × Seeds X a) : vec (ZMod p) (fused H (signal w.1) (signal w.2)) ⬝ᵥ x =
      vec (ZMod p) (signal w.1) ⬝ᵥ x + vec (ZMod p) (signal w.2) ⬝ᵥ y := by
    unfold fused;rw [vec_add,add_dotProduct]
    apply congrArg (_ + ·)
    unfold dotProduct
    apply sum_congr rfl;intro i _
    simp [vec,y,smul_eq_mul];ring
  simp_rw [e,phase_add]
  rw [←univ_product_univ,expect_product]
  simp_rw [←mul_expect]
  rw [←expect_mul,norm_mul,signal_ray,signal_ray,←prod_mul_distrib]
  rfl

theorem subspace_one {W : Submodule (ZMod p) (X → ZMod p)} (hn : 10^6 ≤ n)
    (dist : Far W (Fast.protectedWidth n)) (dim : finrank (ZMod p) W = 1) :
    pr (fun w : seed X => ∀ v : W, vec (ZMod p) (line n w) ⬝ᵥ v.val = 0) ≤ bill n p := by
  have r := tensor_bound dist dim (by decide) (by omega : 0 < n/32)
    (by unfold Fast.protectedWidth;omega) (duo trials (radius n)) (duo_nn _ _) (duo_le _ _)
  rw [pow_one] at r
  apply le_trans _ (r.trans (duo_moment hn p))
  let P (w : seed X) := ∀ v : W, vec (ZMod p) (line n w) ⬝ᵥ v.val = 0
  rw [show pr P = ‖(pr P:ℂ)‖ by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pr_nn _)]]
  unfold pr P
  rw [Complex.ofReal_expect]
  simp_rw [fourier_indicator]
  rw [expect_comm]
  apply (norm_avg _).trans
  exact expect_le_expect fun v _ => (line_ray v.val trials (radius n)).le

theorem guard (hn : 10^6 ≤ n) (dist : Robust A (Fast.protectedWidth n))
    (p : Nat.Primes) (hd : 1 ≤ defect A p) :
    pr (fun w : seed X => vec (PF p) (line n w) ∈ rspace (PF p) A) ≤ bill n p.val := by
  rw [defect_ker] at hd
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨W,sub,sz⟩ := subcode hd
  have far : Far W (Fast.protectedWidth n) := fun v hv => dist p v (sub hv)
  apply le_trans _ (subspace_one (p:=p.val) (W:=W) hn far sz)
  apply pr_mono
  intro w hw v
  have hv : over (PF p) A *ᵥ v.val = 0 := sub v.property
  have van : rspace (PF p) A ≤ orth v.val :=
    rows_le.mpr fun i _ => congrFun hv i
  exact van hw

theorem escapes (hn : 10^6 ≤ n) (s : Fast.Sound A n 1)
    (size : 20*Fintype.card X ≤ 21*n) (price : ∑ p ∈ divisors A.det, invp p ≤ 0.975) :
    ∃ w : seed X, Avoids A (line n w) := by
  let F (p : Nat.Primes) (w : seed X) := vec (PF p) (line n w) ∈ rspace (PF p) Aᵀ
  let S := divisors A.det
  have q : ∑ p ∈ S, bill n p.val < 1 := by
    have cap : (S.card:ℝ) ≤ 0.525*n := by
      have c : 40*(S.card:ℝ) ≤ 21*n := by
        have := Flex.divisor_half s.binary
        exact_mod_cast (show 40*S.card ≤ 21*n by unfold S;omega)
      linarith
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have val : (S.card:ℝ)*(0.011/n) ≤ 0.006 := by rw [←mul_div_assoc,div_le_iff₀ pos];linarith
    unfold bill
    simp_rw [show ∀ p : Nat.Primes, (1.014:ℝ)/p.val = 1.014*invp p from fun p => by
      unfold invp;ring]
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    change ∑ p ∈ S, invp p ≤ _ at price
    linarith only [price,val]
  have pay : pr (fun w => ∃ p ∈ S, F p w) < 1 := by
    apply lt_of_le_of_lt (pr_union S F (fun _ x => x)) _
    apply lt_of_le_of_lt _ q
    apply sum_le_sum
    intro p hp
    exact guard hn s.dist.2 p (by rw [defect_transpose];exact missing_prime p hp s.nz)
  obtain ⟨w,hw⟩ := pr_exists pay
  exact ⟨w,fun p hp e => hw ⟨p,hp,e⟩⟩

end
end BD.Optim.Duplex
