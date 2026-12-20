import Constants.Frame

/-! Concentration with a deterministic displacement. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m a d h k : ℕ}

section
variable {p : ℕ} [Fact p.Prime]

theorem coset_bound (z : X → ℤ) {W : Submodule (ZMod p) (X → ZMod p)}
    (dist : Far W m) (dim : finrank (ZMod p) W = d) (pd : 0 < d) (ph : 0 < h)
    (room : h*d ≤ m) (ev : a*h = 2*k) :
    pr (fun w : Seeds X a => ∀ v : W, vec (ZMod p) (signal w + z) ⬝ᵥ v.val = 0) ≤
      (1/(p:ℝ) + 1/√(3*k+1:ℝ))^d := by
  apply le_trans _ (code_moment dist dim pd ph room ev)
  let P (w : Seeds X a) := ∀ v : W, vec (ZMod p) (signal w + z) ⬝ᵥ v.val = 0
  rw [show pr P = ‖(pr P:ℂ)‖ by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pr_nn _)]]
  unfold pr P
  rw [Complex.ofReal_expect]
  simp_rw [fourier_indicator]
  rw [expect_comm]
  apply (norm_avg _).trans
  apply expect_le_expect
  intro v _
  have f (w : Seeds X a) : phase (vec (ZMod p) (signal w + z) ⬝ᵥ v.val) =
      phase (vec (ZMod p) (signal w) ⬝ᵥ v.val) * phase (vec (ZMod p) z ⬝ᵥ v.val) := by
    rw [vec_add,add_dotProduct,phase_add]
  simp_rw [f]
  rw [← expect_mul,norm_mul,phase_norm,mul_one,signal_ray]

end

variable {A : Matrix X X ℤ}

lemma coset_hit (z : X → ℤ) (dist : Robust A m) (p : Nat.Primes) (hd : d ≤ defect A p)
    (pd : 0 < d) (ph : 0 < h) (room : h*d ≤ m) (ev : a*h = 2*k) :
    pr (fun w : Seeds X a => vec (PF p) (signal w + z) ∈ rspace (PF p) A) ≤
       (1/(p.val:ℝ) + 1/√(3*k+1:ℝ))^d := by
  rw [defect_ker] at hd
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨W,sub,sz⟩ := subcode hd
  have far : Far W m := fun v hv => dist p v (sub hv)
  apply le_trans _ (coset_bound (p:=p.val) z (W:=W) far sz pd ph room ev)
  apply pr_mono
  intro w hw v
  have hv : over (PF p) A *ᵥ v.val = 0 := sub v.property
  have van : rspace (PF p) A ≤ orth v.val :=
    rows_le.mpr fun i _ => congrFun hv i
  exact van hw

end
end BD.Optim
