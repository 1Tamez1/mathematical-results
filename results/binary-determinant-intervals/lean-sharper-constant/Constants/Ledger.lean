import Constants.Favor

/-! A price for every exposed deficiency, with the first missed row free. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w t : ℕ} {u v : ℕ → ℝ} {C : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}

structure ScalePrice (v : ℕ → ℝ) : Prop where
  nn : 0 ≤ v 0
  flat : v 0 = v 1
  mono : Monotone v

def arrears (A : Square n) (s : Finset (Fin n)) (p : Nat.Primes) :=
  s.card - countAt A s p

def ledger (v : ℕ → ℝ) (A : Square n) (s : Finset (Fin n)) :=
  (n:ℝ)/2*v 0 + ∑ p ∈ divisors A.det, (v (arrears A s p)-v 0)

def chargeAt (v : ℕ → ℝ) (A : Square n) (s : Finset (Fin n)) (p : Nat.Primes) (x : Fin n → ℤ) :=
  (v (arrears A s p+1)-v (arrears A s p))*flag (vec (PF p) x ∈ rows (PF p) A s)

def rowExposure (v : ℕ → ℝ) (A : Square n) (s : Finset (Fin n)) (x : Fin n → ℤ) :=
  ∑ p ∈ divisors A.det, chargeAt v A s p x

lemma ledger_repr (v : ℕ → ℝ) (A : Square n) (s : Finset (Fin n)) :
    ledger v A s = ((n:ℝ)/2-(divisors A.det).card)*v 0 +
      ∑ p ∈ divisors A.det, v (arrears A s p) := by
  rw [ledger,sum_sub_distrib,sum_const,nsmul_eq_mul];ring

lemma spare_nn (b : Binary A) : 0 ≤ (n:ℝ)/2-(divisors A.det).card := by
  have half := divisor_half b
  rw [Fintype.card_fin] at half
  rw [sub_nonneg,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact_mod_cast half

lemma ledger_nn (hv : ScalePrice v) (A : Square n) (s : Finset (Fin n)) : 0 ≤ ledger v A s :=
  add_nonneg (mul_nonneg (by positivity) hv.nn)
    (sum_nonneg fun _ _ => sub_nonneg.mpr (hv.mono (Nat.zero_le _)))

lemma ledger_gap (b : Binary A) (uv : ∀ d, v d ≤ u d) (s : Finset (Fin n)) :
    ∑ p ∈ divisors A.det, (u (arrears A s p)-v (arrears A s p)) ≤
      ledger u A s - ledger v A s := by
  rw [ledger_repr,ledger_repr,sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left (uv 0) (spare_nn b)]

lemma ledger_mono (b : Binary A) (uv : ∀ d, v d ≤ u d) (s : Finset (Fin n)) :
    ledger v A s ≤ ledger u A s := sub_nonneg.mp
  ((sum_nonneg fun _ _ => sub_nonneg.mpr (uv _)).trans (ledger_gap b uv s))

lemma ledger_done (b : Binary A) (nz : A.det ≠ 0) (hv : ScalePrice v)
    (endp : C ≤ v (t+1)) (room : ledger v A univ < C) : deficiency A t := by
  intro p
  by_contra! h
  have d : t+1 ≤ arrears A univ p := by
    have eq : countAt A univ p = (over (PF p) A).rank := (rank_over _ _).symm
    rw [defect,Fintype.card_fin] at h
    rw [arrears,eq,card_univ,Fintype.card_fin];omega
  have dv := paid_mem (s:=univ) (p:=p) nz (by unfold arrears at d;omega)
  rw [ledger_repr] at room
  have le := single_le_sum (s:=divisors A.det) (f:=fun a => v (arrears A univ a))
    (fun a _ => hv.nn.trans (hv.mono (Nat.zero_le _))) dv
  exact room.not_ge (((endp.trans (hv.mono d)).trans le).trans
    (le_add_of_nonneg_left (mul_nonneg (spare_nn b) hv.nn)))

lemma exposure_nn (hv : ScalePrice v) (A : Square n) (s : Finset (Fin n)) (x : Fin n → ℤ) :
    0 ≤ rowExposure v A s x := sum_nonneg fun _ _ =>
  mul_nonneg (sub_nonneg.mpr (hv.mono (Nat.le_succ _))) (flag_nn _)

lemma ledger_step (hv : ScalePrice v) (nz : A.det ≠ 0) (hi : i ∉ s) (x : Fin n → ℤ) :
    ledger v (A.updateRow i x) (insert i s) ≤ ledger v A s + rowExposure v A s x := by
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
  have old : ∑ p ∈ divisors B.det, (v (arrears B (insert i s) p)-v 0) ≤
      ∑ p ∈ divisors A.det, (v (arrears B (insert i s) p)-v 0) := by
    apply float_sum
    · exact fun _ => sub_nonneg.mpr (hv.mono (Nat.zero_le _))
    intro p _ h
    apply paid_mem (s:=s) nz
    by_contra! no
    have z : arrears A s p = 0 := Nat.sub_eq_zero_of_le no
    have r := sub p
    rw [z] at r
    exact h (sub_eq_zero.mpr (le_antisymm ((hv.mono r).trans hv.flat.ge)
      (hv.mono (Nat.zero_le _))))
  unfold ledger rowExposure
  rw [add_assoc,←sum_add_distrib]
  apply add_le_add le_rfl (old.trans _)
  apply sum_le_sum
  intro p _
  unfold chargeAt
  by_cases hit : vec (PF p) x ∈ rows (PF p) A s
  · rw [flag_of _ hit,mul_one]
    linarith only [hv.mono (sub p)]
  have same : arrears B (insert i s) p = arrears A s p := by
    unfold arrears countAt
    rw [card_insert_of_notMem hi,eq,rank_grow hit,Nat.succ_sub_succ_eq_sub]
  rw [same]
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (hv.mono (Nat.le_succ _))) (flag_nn _))

end
end BD.Optim.Flex
