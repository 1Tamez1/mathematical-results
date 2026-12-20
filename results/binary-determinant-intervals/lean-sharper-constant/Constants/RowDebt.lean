import Constants.RowTable

/-! The arrears of an exposed prefix change one step at a time. -/
namespace BD.Optim.Coupled
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex Amplify
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w N C a k d t j : ℕ} {u v : ℕ → ℝ} {F G : Table}
    {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
    {Z R S U V : ℝ}

def after (C : ℕ) (A : Square n) (s : Finset (Fin n)) (F : Table)
    (p : Nat.Primes) (x : Fin n → ℤ) :=
  let d := arrears A s p
  if vec (PF p) x ∈ rows (PF p) A s then ticket C F p (d+1) else ticket C F p d

lemma debt_step (C N : ℕ) (h : Fair F) (nz : A.det ≠ 0) (hi : i ∉ s) (x : Fin n → ℤ) :
    debt N C (A.updateRow i x) (insert i s) F ≤
      uninsured N C A F + ∑ p ∈ divisors A.det, after C A s F p x := by
  let B := A.updateRow i x
  have eq (p : Nat.Primes) : rows (PF p) B (insert i s) =
      grow (rows (PF p) A s) (vec (PF p) x) := by
    have old : rows (PF p) B s = rows (PF p) A s := rows_congr fun j hj =>
      updateRow_ne (show j ≠ i by rintro rfl;contradiction)
    rw [rows_insert,old,show B i=x from updateRow_self]
  have sub (p : Nat.Primes) : arrears B (insert i s) p ≤ arrears A s p+1 := by
    have m : countAt A s p ≤ countAt B (insert i s) p := by
      unfold countAt;rw [eq];exact finrank_mono (le_grow _ _)
    rw [arrears,arrears,card_insert_of_notMem hi];omega
  have old : ∑ p ∈ divisors B.det, (ticket C F p (arrears B (insert i s) p)-ticket C F p 0) ≤
      ∑ p ∈ divisors A.det, (ticket C F p (arrears B (insert i s) p)-ticket C F p 0) := by
    apply float_sum
    · exact fun _ => sub_nonneg.mpr (h.mono _ (Nat.zero_le _))
    intro p _ ne
    apply paid_mem (s:=s) nz
    by_contra! no
    have z : arrears A s p=0 := Nat.sub_eq_zero_of_le no
    have w := sub p
    rw [z] at w
    exact ne (sub_eq_zero.mpr (le_antisymm ((h.mono _ w).trans (h.start _).ge)
      (h.mono _ (Nat.zero_le _))))
  rw [debt_repr]
  apply le_trans (add_le_add le_rfl old)
  rw [sum_sub_distrib,uninsured,add_sub_left_comm,add_comm]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro p _
  unfold after
  split
  · exact h.mono _ (sub p)
  next hit =>
    have same : arrears B (insert i s) p = arrears A s p := by
      unfold arrears countAt
      rw [card_insert_of_notMem hi,eq,rank_grow hit,Nat.succ_sub_succ_eq_sub]
    rw [same]

lemma line_bound [NeZero n] (r : Rate) (hr : 2*r.a<1)
    (D : (Fin n → ℤ) →+ ℝ) (K : Type) [Field K]
    (V : Submodule K (Fin n → K)) (d : ℕ) (size : finrank K V+d ≤ Fintype.card (Fin n)) :
    ((coin r).iid (Fin n)).E (fun w => |D (trial (best D) w)| *
        flag (vec K (trial (best D) w) ∈ V)) ≤
      secondRisk r d * ((coin r).iid (Fin n)).E (fun w => |D (trial (best D) w)|) := by
  let μ := (coin r).iid (Fin n)
  let P (w) := vec K (trial (best D) w) ∈ V
  have av : (1-2*r.a)*value D ≤ μ.E (fun w => |D (trial (best D) w)|) :=
    Amplify.line_paid r D _ (best_bits D) (optimal D)
  have hl : 0 ≤ value D := abs_nonneg _
  have hh : 0 < 1-2*r.a := by linarith
  have hμ : 0 ≤ μ.E (fun w => |D (trial (best D) w)|) := (mul_nonneg hh.le hl).trans av
  unfold secondRisk
  rw [min_mul_of_nonneg _ _ hμ,one_mul]
  apply le_min
  · exact μ.mono (fun w => mul_le_of_le_one_right (abs_nonneg _) (flag_le _))
  calc
    _ ≤ μ.E (fun w => value D * flag (P w)) :=
      μ.mono fun w => mul_le_mul_of_nonneg_right
        (optimal D _ (trial_bit (best_bits D) w)) (flag_nn _)
    _ = value D * μ.prob P := μ.factor _ _
    _ ≤ value D * (1-r.a)^d := mul_le_mul_of_nonneg_left (biased_pivots r _ (best_bits D) V d size) hl
    _ = (1-r.a)^d/(1-2*r.a) * ((1-2*r.a)*value D) := by rw [←mul_assoc,div_mul_cancel₀ _ hh.ne',mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left av (div_nonneg (pow_nonneg (by linarith) d) hh.le)

end
end BD.Optim.Coupled
