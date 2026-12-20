import Constants.Tensor
import Proof.Coding

/-! A finite-field concentration theorem for binary rows and sums of
binary rows. No asymptotic or external small-ball theorem is used. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m a d h k : ℕ}

abbrev Seeds (X : Type) (a : ℕ) := X → Fin a → Bool
def token (b : Bool) : ℤ := if b then 1 else 0
def digit (w : Fin a → Bool) : ℤ := (∑ i, token (w i)) - (a/2:ℕ)
def signal (w : Seeds X a) : X → ℤ := fun i => digit (w i)

lemma digit_limits (w : Fin a → Bool) : |digit w| ≤ ((a+1)/2:ℕ) := by
  have pos : 0 ≤ ∑ i, token (w i) := sum_nonneg fun i _ => by unfold token; split <;> norm_num
  have up : ∑ i, token (w i) ≤ a := by
    simpa using sum_le_card_nsmul univ (fun i => token (w i)) 1
      (fun i _ => by change token (w i) ≤ 1; unfold token; split <;> norm_num)
  rw [digit,abs_le]; omega

lemma signal_bit (w : Seeds X 1) (i : X) : Bit (signal w i) := by
  have e : signal w i = token (w i 0) := by simp [signal,digit]
  rw [e]; unfold token; split
  · exact one_bit
  exact zero_bit

lemma phase_product {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    (f : I → Ω → ℂ) :
    (𝔼 w : I → Ω, ∏ i, f i (w i)) = ∏ i, (𝔼 x, f i x) := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    Fintype.card_fun,prod_const,card_univ,Nat.cast_pow]

lemma norm_avg {I : Type} [Fintype I] (f : I → ℂ) :
    ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

section
variable {p : ℕ} [Fact p.Prime]

lemma digit_ray (x : ZMod p) (a : ℕ) :
    ‖𝔼 w : Fin a → Bool, phase ((digit w:ZMod p) * x)‖ = ray x ^ a := by
  let c := phase (-((↑(a/2:ℕ):ZMod p)*x))
  let f (b : Bool) := phase ((token b:ZMod p)*x)
  have e (w : Fin a → Bool) : phase ((digit w:ZMod p)*x) = (∏ i, f (w i))*c := by
    rw [digit,Int.cast_sub,Int.cast_natCast,Int.cast_sum,sub_mul,sub_eq_add_neg,phase_add,
      sum_mul,phase_sum]
  have r : (𝔼 b, f b) = (1+phase x)/2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    simp [f,token,add_comm]
  simp_rw [e]
  rw [←expect_mul,phase_product (fun (_ : Fin a) b => f b),prod_const,card_univ,
    Fintype.card_fin,norm_mul,show ‖c‖=1 from phase_norm _,mul_one,norm_pow,r]
  rfl

lemma signal_ray (x : X → ZMod p) (a : ℕ) :
    ‖𝔼 w : Seeds X a, phase (vec (ZMod p) (signal w) ⬝ᵥ x)‖ = ∏ i, ray (x i)^a := by
  simp only [dotProduct,vec,signal,phase_sum]
  rw [phase_product (fun i w => phase ((digit w:ZMod p)*x i)),norm_prod]
  exact prod_congr rfl fun i _ => digit_ray _ _

lemma fourier_indicator (W : Submodule (ZMod p) (X → ZMod p)) (y : X → ZMod p) :
    (flag (∀ v : W, y ⬝ᵥ v.val = 0) : ℂ) = 𝔼 v : W, phase (y ⬝ᵥ v.val) := by
  rw [Fintype.expect_eq_sum_div_card,orthogonal_sum (fun v : W => y ⬝ᵥ v.val)
    (fun u v => dotProduct_add _ _ _)]
  split
  next b =>
    rw [flag_of _ b,div_self (by exact_mod_cast Fintype.card_ne_zero)]
    norm_num
  next b => rw [flag_not _ b]; simp

theorem signal_bound {W : Submodule (ZMod p) (X → ZMod p)}
    (dist : Far W m) (dim : finrank (ZMod p) W = d) (pd : 0 < d) (ph : 0 < h)
    (room : h*d ≤ m) (ev : a*h = 2*k) :
    pr (fun w : Seeds X a => ∀ v : W, vec (ZMod p) (signal w) ⬝ᵥ v.val = 0) ≤
      (1/(p:ℝ) + 1/√(3*k+1:ℝ))^d := by
  apply le_trans _ (code_moment dist dim pd ph room ev)
  let P (w : Seeds X a) := ∀ v : W, vec (ZMod p) (signal w) ⬝ᵥ v.val = 0
  rw [show pr P = ‖(pr P:ℂ)‖ by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pr_nn _)]]
  unfold pr P
  rw [Complex.ofReal_expect]
  simp_rw [fourier_indicator]
  rw [expect_comm]
  apply (norm_avg _).trans
  exact expect_le_expect fun v _ => (signal_ray v.val a).le

end

def Robust {X : Type} [Fintype X] (A : Matrix X X ℤ) (m : ℕ) :=
  ∀ p : Nat.Primes, Far (LinearMap.ker (over (PF p) A).mulVecLin) m

variable {A : Matrix X X ℤ}

lemma robust_hit (dist : Robust A m) (p : Nat.Primes) (hd : d ≤ defect A p)
    (pd : 0 < d) (ph : 0 < h) (room : h*d ≤ m) (ev : a*h = 2*k) :
    pr (fun w : Seeds X a => vec (PF p) (signal w) ∈ rspace (PF p) A) ≤
       (1/(p.val:ℝ) + 1/√(3*k+1:ℝ))^d := by
  rw [defect_ker] at hd
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨W,sub,sz⟩ := subcode hd
  have far : Far W m := fun v hv => dist p v (sub hv)
  apply le_trans _ (signal_bound (p:=p.val) (W:=W) far sz pd ph room ev)
  apply pr_mono
  intro w hw v
  have hv : over (PF p) A *ᵥ v.val = 0 := sub v.property
  have van : rspace (PF p) A ≤ orth v.val :=
    rows_le.mpr fun i _ => congrFun hv i
  exact van hw

end
end BD.Optim
