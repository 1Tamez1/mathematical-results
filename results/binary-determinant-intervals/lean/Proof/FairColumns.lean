import Proof.TestNormals
import Proof.Frame
import Proof.Tails

/-! Append independent fair columns. The cost of the new subspace is
two to its codimension minus one. Its expectation contracts geometrically. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Field K]

lemma fair_bit (i : Y) (P : (Y → Bool) → Prop)
    (exc : ∀ w, P (Function.update w i true) → ¬P (Function.update w i false)) :
    pr P ≤ 1/2 := by
  rw [pr_resample i P]
  apply expect_le univ_nonempty
  intro w _
  rw [pr,avg_bool]
  by_cases h : P (Function.update w i true)
  · rw [flag_of _ h,flag_not _ (exc w h)]; norm_num
  rw [flag_not _ h,zero_add]
  exact div_le_div_of_nonneg_right (flag_le _) (by norm_num)

lemma bitrow_diff (w : X → Bool) (i : X) :
    bitrow (Function.update w i true) - bitrow (Function.update w i false) =
    Pi.single i 1 := by
  ext j
  by_cases h : j=i
  · subst j; simp [bitrow]
  simp [bitrow,h]

lemma fair_miss {V : Submodule K (X → K)} (h : V ≠ ⊤) :
    pr (fun w : X → Bool => vec K (bitrow w) ∈ V) ≤ 1/2 := by
  have t := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,finrank_pi] at t
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (outside V).card by have := outside_bound V; omega)
  apply fair_bit i
  intro w a b
  have c := V.sub_mem a b
  rw [←vec_sub,bitrow_diff,vec_single] at c
  exact mem_outside.mp hi (by simpa [axis] using c)

def cost (V : Submodule K (X → K)) : ℝ := 2^(Fintype.card X-finrank K V)-1

lemma cost_nn (V : Submodule K (X → K)) : 0 ≤ cost V :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

lemma cost_flag (V : Submodule K (X → K)) : flag (V ≠ ⊤) ≤ cost V := by
  by_cases h : V = ⊤
  · rw [flag_not _ (not_not.mpr h)]
    exact cost_nn _
  rw [flag_of _ h,cost,le_sub_iff_add_le]
  have t := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,finrank_pi] at t
  rw [one_add_one_eq_two]
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ Fintype.card X-finrank K V by omega)

lemma cost_at (V : Submodule K (X → K)) (v : X → K) :
    cost (grow V v) ≤ cost V / 2 * (1 + flag (v ∈ V)) := by
  by_cases h : v ∈ V
  · rw [flag_of _ h,le_antisymm (grow_le.mpr ⟨le_rfl,h⟩) (le_grow V v)]
    linarith
  rw [flag_not _ h,add_zero,mul_one,cost,cost]
  have e := (grow V v).finrank_le
  rw [finrank_pi] at e
  rw [show Fintype.card X - finrank K V = Fintype.card X - finrank K (grow V v) + 1 by
    have := rank_grow h; omega,pow_succ]
  linarith

lemma cost_step (V : Submodule K (X → K)) :
    (𝔼 b : X → Bool, cost (grow V (vec K (bitrow b)))) ≤ (3/4) * cost V := by
  by_cases h : V = ⊤
  · subst V
    have e (b : X → Bool) : grow (⊤ : Submodule K (X → K)) (vec K (bitrow b)) = ⊤ :=
      top_unique (le_grow _ _)
    simp_rw [e,Fintype.expect_const]
    simp [cost]
  apply (expect_le_expect (s:=univ) (fun b _ => cost_at V (vec K (bitrow b)))).trans
  rw [←mul_expect,expect_add_distrib,Fintype.expect_const]
  have l := fair_miss h
  unfold pr at l
  nlinarith only [mul_le_mul_of_nonneg_left l (cost_nn V)]

lemma columns_moment (V : Submodule K (X → K)) (s : Finset Y) :
    (𝔼 w : Y → X → Bool, cost (V ⊔ rows K (fun i => bitrow (w i)) s)) ≤
      (3/4)^s.card * cost V := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [resample i,mul_expect]
    apply expect_le_expect
    intro w _
    have eq (b : X → Bool) :
        V ⊔ rows K (fun j => bitrow (Function.update w i b j)) (insert i s) =
        grow (V ⊔ rows K (fun j => bitrow (w j)) s) (vec K (bitrow b)) := by
      have rs : rows K (fun j => bitrow (Function.update w i b j)) s =
          rows K (fun j => bitrow (w j)) s := by
        apply rows_congr
        intro j hj
        rw [Function.update_of_ne (show j≠i by rintro rfl; contradiction)]
      rw [rows_insert,rs,Function.update_self,grow,grow,sup_assoc]
    simp_rw [eq]
    exact cost_step _

def columns (w : X → Y → Bool) : Matrix X Y ℤ := of (fun i => bitrow (w i))

lemma columns_bit (w : X → Y → Bool) : Binary (columns w) := fun i j => bits (w i) j

lemma columns_bound (V : Submodule K (X → K)) (d : ℕ)
    (hd : Fintype.card X - finrank K V ≤ d) (hk : 16*d ≤ Fintype.card Y) :
    pr (fun w : X → Y → Bool => V ⊔ rspace K (columns w)ᵀ ≠ ⊤) ≤
      exp (-(Fintype.card Y:ℝ)/16) := by
  let e : (X → Y → Bool) ≃ (Y → X → Bool) := ⟨Function.swap,Function.swap,
    fun _ => rfl,fun _ => rfl⟩
  apply (expect_le_expect (fun w _ => cost_flag (V ⊔ rspace K (columns w)ᵀ))).trans
  apply (Fintype.expect_equiv e _ (fun w => cost (V ⊔
      rows K (fun i => bitrow (w i)) univ)) (fun _ => rfl)).le.trans
  apply (columns_moment V (univ : Finset Y)).trans
  rw [card_univ]
  have u := pow_to_exp (by norm_num : (0:ℝ) ≤ 3/4)
    (by linarith [add_one_le_exp (-(1:ℝ)/4)] : 3/4 ≤ exp (-(1:ℝ)/4)) (Fintype.card Y)
  have v : cost V ≤ exp ((d:ℝ)*1) :=
    (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans
      ((pow_le_pow_right₀ (by norm_num) hd).trans (pow_to_exp (by norm_num) two_exp d))
  apply (mul_le_mul u v (cost_nn _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  have : 16*(d:ℝ) ≤ Fintype.card Y := by exact_mod_cast hk
  linarith

lemma prim_miss {A : Matrix X X ℤ} {d : ℕ} (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A d) (hk : 16*d ≤ Fintype.card Y) :
    pr (fun w : X → Y → Bool => ¬PrimRows (start A (columns w)) (topSet X Y)) ≤
      (Fintype.card X:ℝ)^2 * exp (-(Fintype.card Y:ℝ)/16) := by
  let f (p : Nat.Primes) (w : X → Y → Bool) :=
    rspace (PF p) Aᵀ ⊔ rspace (PF p) (columns w)ᵀ ≠ ⊤
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((divisors A.det).card:ℝ) ≤ (Fintype.card X:ℝ)^2 by
      rw [sq]; exact_mod_cast binary_count b) (exp_pos _).le)
  apply pr_union_le _ f
  · intro w hw
    by_contra! h
    apply hw
    apply start_prim
    intro p
    by_cases v : rspace (PF p) Aᵀ = ⊤
    · exact top_unique (v ▸ le_sup_left)
    have lt := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr v)
    rw [col_width,finrank_top,finrank_pi] at lt
    exact not_ne_iff.mp (h p ((mem_divisors nz).mpr (defect_positive.mp (Nat.sub_pos_of_lt lt))))
  intro p _
  exact columns_bound _ d (by rw [col_width]; exact df p) hk

end
end BD.Fair
