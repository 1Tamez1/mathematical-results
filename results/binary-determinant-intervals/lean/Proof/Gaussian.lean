import Proof.CharSum

/-! A telescoping bound for the Gaussian sums used in the Fourier proof (Appendix B of the paper).
This proof uses no infinite sums or measure theory. -/
namespace BD.Fair
open Finset Real
open scoped Classical BigOperators
noncomputable section

lemma gaussian_step (x h : ℝ) (a : 0 ≤ x) (b : 0 < h) :
    exp (-2*(x+h)^2) ≤ 2/h * (1/(1+x) - 1/(1+(x+h))) := by
  rw [neg_mul,exp_neg]
  have e := add_one_le_exp (2*(x+h)^2)
  calc
    _ ≤ 2/(1+(x+h))^2 := by
      rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1-(x+h))]
    _ ≤ 2/((1+x)*(1+(x+h))) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    _ = _ := by field_simp; ring

def gaussian (h : ℝ) (i : ℕ) := exp (-2*((i:ℝ)*h)^2)

lemma gaussian_tail (s : ℕ) (h : ℝ) (b : 0 < h) :
    ∑ i ∈ range s, gaussian h (i+1) ≤ 2/h := by
  let f (i : ℕ) := 1/(1+(i:ℝ)*h)
  calc
    _ ≤ ∑ i ∈ range s, (2/h) * (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      unfold gaussian f
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact gaussian_step _ _ (by positivity) b
    _ = 2/h * (f 0 - f s) := by rw [←mul_sum,sum_range_sub']
    _ ≤ 2/h := by
      have z : 0 ≤ f s := by unfold f; positivity
      have u : f 0 = 1 := by simp [f]
      exact mul_le_of_le_one_right (by positivity) (by linarith)

variable {p m : ℕ} [NeZero p]

lemma sum_shift (h : ℝ) (b : 0 < h) :
    ∑ a ∈ (univ.erase (0 : ZMod p)), gaussian h a.val ≤ 2/h := by
  let f (i : ℕ) := gaussian h (i+1)
  let s := univ.erase (0 : ZMod p)
  let g (a : ZMod p) := a.val - 1
  have pos (a : ZMod p) (ha : a ∈ s) : 0 < a.val :=
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (mem_erase.mp ha).1)
  have inj : Set.InjOn g s := by
    intro x hx y hy e
    have := pos x hx
    have := pos y hy
    apply ZMod.val_injective p
    unfold g at e; omega
  have sub : s.image g ⊆ range p := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (ZMod.val_lt a))
  apply le_trans _ (gaussian_tail p h b)
  change _ ≤ ∑ i ∈ range p, f i
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=f)
    (fun _ _ _ => (exp_pos _).le))
  rw [sum_image inj]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  unfold f g
  rw [Nat.sub_add_cancel (pos i hi)]

lemma gaussian_paired (h : ℝ) (b : 0 < h) :
    ∑ a ∈ univ.erase (0 : ZMod p), gaussian h (radius a) ≤ 4/h := by
  let s := univ.erase (0 : ZMod p)
  have e : ∑ a ∈ s, gaussian h (-a).val = ∑ a ∈ s, gaussian h a.val := by
    refine sum_bij' (fun a _ => -a) (fun a _ => -a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ha).1,mem_univ _⟩
    · intro a ha; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ha).1,mem_univ _⟩
    · intro a _; simp
    · intro a _; simp
    intro _ _; rfl
  calc
    _ ≤ ∑ a ∈ s, (gaussian h a.val + gaussian h (-a).val) := by
      apply sum_le_sum
      intro a _
      rcases le_total a.val (-a).val with u|u
      · rw [radius,min_eq_left u]; exact le_add_of_nonneg_right (exp_pos _).le
      rw [radius,min_eq_right u]; exact le_add_of_nonneg_left (exp_pos _).le
    _ ≤ _ := by
      rw [sum_add_distrib,e]
      have z : ∑ a ∈ s, gaussian h a.val ≤ 2/h := sum_shift h b
      rw [show (4:ℝ)/h=2/h+2/h by ring]; exact add_le_add z z

theorem scalar_decay (hm : 0 < m) :
    (𝔼 a : ZMod p, ‖phase a‖^m) ≤ 1/(p:ℝ) + 4/√(m:ℝ) := by
  let h := √(m:ℝ)/p
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have sm : 0 < √(m:ℝ) := by positivity
  have b : 0 < h := div_pos sm hp
  have one (a : ZMod p) : ‖phase a‖^m ≤ gaussian h (radius a) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (phase_decay a) m).trans_eq
    rw [←exp_nat_mul,gaussian]
    unfold h
    rw [mul_pow,div_pow,div_pow,sq_sqrt (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,←add_sum_erase _ _ (mem_univ (0 : ZMod p)),
    phase_zero,norm_one,one_pow]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl
    ((sum_le_sum (fun a _ => one a)).trans (gaussian_paired h b))) hp.le)
  unfold h; exact le_of_eq (by field_simp)

end
end BD.Fair
