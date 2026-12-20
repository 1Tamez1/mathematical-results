import Proof.CubeTransfer

/-! Average subset size and an elementary exponential estimate on
layers below one quarter of the size of the ground set. -/
namespace BD.Cube
open Real Finset Filter
noncomputable section

variable {k : ℕ}

lemma generating (U : Sets k) (x : ℝ) :
    ∑ S ∈ U.powerset, x^S.card = (1+x)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [sum_powerset_insert ha,card_insert_of_notMem ha,pow_succ,ih]
    have eq : ∑ S ∈ U.powerset, x^(insert a S).card =
        ∑ S ∈ U.powerset, x^S.card*x := by
      apply sum_congr rfl
      intro S h
      rw [card_insert_of_notMem (fun m => ha (mem_powerset.mp h m)),pow_succ]
    rw [eq,←sum_mul,ih]
    ring

lemma sizes (U : Sets k) : ∑ S ∈ U.powerset, (S.card:ℝ) = U.card/2*(2:ℝ)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [sum_powerset_insert ha,card_insert_of_notMem ha,pow_succ,ih]
    have eq : ∑ S ∈ U.powerset, ((insert a S).card:ℝ) =
        ∑ S ∈ U.powerset, ((S.card:ℝ)+1) := by
      apply sum_congr rfl
      intro S h
      rw [card_insert_of_notMem (fun m => ha (mem_powerset.mp h m)),Nat.cast_succ]
    rw [eq,sum_add_distrib,ih,sum_const,card_powerset,nsmul_eq_mul]
    push_cast
    ring

lemma all_sizes (k : ℕ) : ∑ S : Sets k, (S.card:ℝ) = k/2*(2:ℝ)^k := by
  simpa using sizes (univ:Sets k)

def weight (S : Sets k) : ℝ := (6/5:ℝ)^k * (1/2:ℝ)^S.card

lemma weight_nonneg (S : Sets k) : 0 ≤ weight S := by
  unfold weight
  positivity

lemma weight_one {S : Sets k} (a : 4*S.card ≤ k) : 1 ≤ weight S := by
  have cmp : (2:ℝ)^S.card ≤ (6/5:ℝ)^k := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5) a)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold weight
  rw [div_pow (1:ℝ) 2,one_pow,←mul_div_assoc,mul_one]
  exact (one_le_div (by positivity)).mpr cmp

lemma weight_sum (k : ℕ) : ∑ S : Sets k, weight S = (2:ℝ)^k * (9/10:ℝ)^k := by
  have h : ∑ S : Sets k, (1/2:ℝ)^S.card = (1+1/2:ℝ)^k := by
    simpa using generating (univ:Sets k) (1/2)
  unfold weight
  rw [←mul_sum,h,←mul_pow,←mul_pow]
  norm_num

def Tail (k : ℕ) := (k:ℝ)^2 * (9/10:ℝ)^k ≤ 1

theorem tail_eventually : ∀ᶠ k : ℕ in atTop, Tail k :=
  (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0:ℝ) ≤ 9/10 by norm_num)
    (by norm_num)).eventually (ge_mem_nhds (by norm_num))

lemma total_at {d R : ℕ} (aux : (k:ℝ)*(9/10:ℝ)^k ≤ 1/(R:ℝ)) {D : Sets k → ℝ}
    (h : ∀ S : Sets k, (d:ℝ)*(S.card-1:ℝ)*log 2 + d/2*log d ≤
      log (D S) + d/(R:ℝ) + 2*d*k*weight S) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/(R:ℝ)) ≤
      ∑ S, log (D S) := by
  have q := Finset.sum_le_sum (s:=univ) (fun S _ => h S)
  simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,all_sizes,weight_sum] at q
  have e := mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ (2:ℝ)*d*(2:ℝ)^k)
  simp only [div_eq_mul_inv] at q e ⊢
  linarith only [q,e]

lemma total {d : ℕ} (p : 0 < k) (a : Tail k) {D : Sets k → ℝ}
    (h : ∀ S : Sets k, (d:ℝ)*(S.card-1:ℝ)*log 2 + d/2*log d ≤
      log (D S) + d/(k:ℝ) + 2*d*k*weight S) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/(k:ℝ)) ≤
      ∑ S, log (D S) := by
  have pos : 0 < (k:ℝ) := by positivity
  have aux : (k:ℝ) * (9/10:ℝ)^k ≤ 1/k := by
    rw [le_div_iff₀ pos]
    unfold Tail at a
    linarith
  exact total_at aux h

end
end BD.Cube
