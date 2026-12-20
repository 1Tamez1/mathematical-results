import Constants.Collisions

/-! Exact moments of a uniform interval of any positive length.
Translation to a centered interval preserves the norm. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped ComplexConjugate
variable {p T i j k d : ℕ}

variable [NeZero p] {x : ZMod p}

def arc (T : ℕ) (x : ZMod p) := ‖intervalSum T (phase x)/(T:ℂ)‖

lemma arc_nn (T : ℕ) (x : ZMod p) : 0 ≤ arc T x := norm_nonneg _

lemma arc_le (T : ℕ) (x : ZMod p) : arc T x ≤ 1 := by
  rw [arc,norm_div,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  unfold intervalSum
  exact (norm_sum_le _ _).trans (by simp [norm_pow])

lemma mirror (T : ℕ) (x : ZMod p) : conj (intervalSum T (phase x)) =
    intervalSum T (phase (-x)) := by
  have id : phase x * phase (-x) = 1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  have c : conj (phase x) = phase (-x) := by
    apply mul_left_cancel₀ (show phase x ≠ 0 by intro h; rw [h,zero_mul] at id; exact zero_ne_one id)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,id]; norm_num
  simp [intervalSum,c]

lemma arc_even (T k : ℕ) (x : ZMod p) :
    (arc T x : ℂ)^(2*k) = (intervalSum T (phase x))^k * (intervalSum T (phase (-x)))^k /
      (T:ℂ)^(2*k) := by
  rw [pow_mul,←Complex.ofReal_pow,arc,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,
    map_div₀,mirror,map_natCast,div_mul_div_comm,div_pow,mul_pow,←sq,←pow_mul]

lemma arc_credit (T k : ℕ) :
    (𝔼 x : ZMod p, arc T x^(2*k)) = (collisions T p k:ℝ)/(T:ℝ)^(2*k) := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [arc_even]
  rw [←sum_div,collision_sum]
  have np : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  rw [div_right_comm,mul_div_cancel_right₀ _ np]

lemma arc_digit (T : ℕ) (x : ZMod p) :
    ‖𝔼 j : Fin T, phase ((digitAt j:ZMod p) * x)‖ = arc T x := by
  let c := phase (-((shift T:ZMod p)*x))
  have e (j : Fin T) : phase ((digitAt j:ZMod p)*x) = phase x ^ j.val * c := by
    rw [digitAt,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,sub_eq_add_neg,
      phase_add,phase_mul]
  simp_rw [e]
  rw [←expect_mul,norm_mul,show ‖c‖=1 from phase_norm _,mul_one,
    Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  rfl

lemma arc_line [Fact p.Prime] {X : Type} [Fintype X] [DecidableEq X] (x : X → ZMod p) (T : ℕ) :
    ‖𝔼 w : X → Fin T, phase (vec (ZMod p) (lineBox w) ⬝ᵥ x)‖ =
      ∏ i, arc T (x i) := by
  simp only [dotProduct,vec,lineBox,phase_sum]
  rw [phase_product (fun i w => phase ((digitAt w:ZMod p)*x i)),norm_prod]
  exact prod_congr rfl fun i _ => arc_digit _ _

lemma packed_arc [Fact p.Prime] {X : Type} [Fintype X] [DecidableEq X]
    {W : Submodule (ZMod p) (X → ZMod p)} (dim : finrank (ZMod p) W = d)
    (sets : ∃ S : Fin (2*k) → Finset X, (∀ i, (S i).card = d ∧ Sees W (S i)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j))) (pk : 0 < k) :
    pr (fun w : X → Fin T => ∀ v : W, vec (ZMod p) (lineBox w) ⬝ᵥ v.val = 0) ≤
      ((collisions T p k:ℝ)/(T:ℝ)^(2*k))^d := by
  rw [←arc_credit]
  apply le_trans _ (bases_tensor (by omega) dim sets (arc T) (arc_nn T) (arc_le T))
  let P (w : X → Fin T) := ∀ v : W, vec (ZMod p) (lineBox w) ⬝ᵥ v.val = 0
  rw [show pr P = ‖(pr P:ℂ)‖ by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pr_nn _)]]
  unfold pr P
  rw [Complex.ofReal_expect]
  simp_rw [fourier_indicator]
  rw [expect_comm]
  apply (norm_avg _).trans
  exact expect_le_expect fun v _ => (arc_line v.val T).le

theorem packed_clash {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
    (b : Binary A) (nz : A.det ≠ 0) (p : Nat.Primes) (hd : d ≤ defect A p)
    (rate : Allows p.val (2*k) d) (pk : 0 < k) :
    pr (clash T A p) ≤ ((collisions T p.val k:ℝ)/(T:ℝ)^(2*k))^d := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [defect_ker] at hd
  obtain ⟨W,sub,sz⟩ := subcode hd
  have sets := packed_info b nz rate sub sz
  apply le_trans _ (packed_arc (p:=p.val) (T:=T) (W:=W) sz sets pk)
  apply pr_mono
  intro w hw v
  have hv : over (PF p) A *ᵥ v.val = 0 := sub v.property
  have van : rspace (PF p) A ≤ orth v.val :=
    rows_le.mpr fun i _ => congrFun hv i
  exact van hw


end
end BD.Optim.Flex
