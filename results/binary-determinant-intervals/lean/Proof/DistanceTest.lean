import Proof.DistanceRank

/-! Conditional modular estimates after literal distance conditioning. -/
namespace BD.Distance
open BD.Fair
open Finset Matrix Module Submodule Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {m n k T L : ℕ} {H : Pad X k}

lemma stall_estimates (short : FewShort H (topSet X (Fin k)) m L) (pos : 0 < m)
    {i : Fin k} (hi : i.val < early k L) (p : Nat.Primes) (w : SeedsD X k) :
    let a := pr (fun x => stalls H p i (Function.update w i x))
    a ≤ 12*(1/(p.val:ℝ)^(early k L-i.val+20) + exp (-2*(m:ℝ)/(p.val:ℝ)^2)) ∧
    a ≤ 12*(1/(p.val:ℝ) + 4/√(m:ℝ)) := by
  let V := panel H p w i.val
  have sub : rows (PF p) H (topSet X (Fin k)) ≤ V := by
    apply rows_le.mpr
    rintro (j|j) hj
    · rw [←run_top H w i.isLt.le j]; exact mem_rows (known_left _)
    exact (top_right _ hj).elim
  have room : finrank (PF p) V + L + (early k L-i.val+20) ≤ Fintype.card (Both X k) := by
    have d : finrank (PF p) V ≤ Fintype.card X + i.val :=
      (rows_rank_le _ _).trans_eq (known_card i.isLt.le)
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right d _) _)
    simp only [Both,Fintype.card_sum,Fintype.card_fin]
    unfold early at *
    omega
  have pair := estimates p V sub short room pos
  have cost : pr (fun x => stalls H p i (Function.update w i x)) ≤
      12 * pr (fun x => vec (PF p) (bitrow x) ∈ V) := by
    have prev (x) : run H (Function.update w i x) i.val = run H w i.val :=
      run_past _ _ le_rfl _
    simp only [stalls,newRow,panel,prev,Function.update_self]
    exact conditional_cost (accepted (run H w i.val) i) (fun x => vec (PF p) (bitrow x) ∈ V)
  exact ⟨cost.trans (mul_le_mul_of_nonneg_left pair.1 (by norm_num)),
    cost.trans (mul_le_mul_of_nonneg_left pair.2 (by norm_num))⟩

lemma small_stall (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) {i : Fin k}
    (hi : i.val < early k L) (p : Nat.Primes) (hp : p.val ≤ T) (w : SeedsD X k) :
    pr (fun x => stalls H p i (Function.update w i x)) ≤
      6 * ((1/2:ℝ)^(early k L-i.val) / 1024 * (1/(p.val:ℝ))^2 + 2/(T:ℝ)^3) := by
  apply (stall_estimates short (by unfold Flip.m; omega) hi p w).1.trans
  rw [show (12:ℝ) = 6*2 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_add,←one_div_pow]
  apply add_le_add _ (by rw [←mul_one_div (2:ℝ) ((T:ℝ)^3)]; exact mul_le_mul_of_nonneg_left (r.gaussian p hp) (by norm_num))
  have pp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hp2 : 1/(p.val:ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.property.two_le)
  let a := early k L-i.val
  rw [show early k L-i.val+20 = a+18+2 by omega, pow_add _ (a+18),←mul_assoc]
  have v := pow_le_pow_left₀ (by positivity) hp2 (a+18)
  rw [pow_add (1/2:ℝ) a] at v
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change _ ≤ (1/2:ℝ)^a / 1024
  linarith [show 0 ≤ (1/2:ℝ)^a by positivity]

lemma large_stall (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) {i : Fin k}
    (hi : i.val < early k L) (p : Nat.Primes) (hp : T < p.val) (w : SeedsD X k) :
    pr (fun x => stalls H p i (Function.update w i x)) ≤ 24/(T:ℝ) := by
  apply (stall_estimates short (by unfold Flip.m; omega) hi p w).2.trans
  have a := one_div_le_one_div_of_le r.pos (show (T:ℝ) ≤ p.val by exact_mod_cast hp.le)
  have pt := r.pos
  have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) (by positivity) r.root
  have d : 4/(4*(T:ℝ)) = 1/(T:ℝ) := by field_simp
  rw [d] at b
  rw [← mul_one_div (24:ℝ) (T:ℝ)]
  linarith only [a,b]

end
end BD.Distance
