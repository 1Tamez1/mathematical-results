import Proof.PivotRank

/-! Conditional modular estimates after choosing the pivot bit. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {m n k T L : ℕ} {H : Pad X k}

lemma estimates_at (short : FewShort H (topSet X (Fin k)) m L) (pos : 0 < m)
    {i : Fin k} (hi : i.val < early k L) (p : Nat.Primes) (w : Seeds X k) :
    let a := pr (fun x => miss H p i (Function.update w i x))
    a ≤ 2*(1/(p.val:ℝ)^(early k L-i.val+20) + exp (-2*(m:ℝ)/(p.val:ℝ)^2)) ∧
    a ≤ 2*(1/(p.val:ℝ) + 4/√(m:ℝ)) := by
  let V := space H p w i.val
  have sub : rows (PF p) H (topSet X (Fin k)) ≤ V := by
    apply rows_le.mpr
    rintro (j|j) hj
    · rw [←history_top H w i.isLt.le j]; exact mem_rows (known_left _)
    exact (top_right _ hj).elim
  have room : finrank (PF p) V + L + (early k L-i.val+20) ≤ Fintype.card (Both X k) := by
    have d : finrank (PF p) V ≤ Fintype.card X + i.val :=
      (rows_rank_le _ _).trans_eq (known_card i.isLt.le)
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right d _) _)
    simp only [Both,Fintype.card_sum,Fintype.card_fin]
    unfold early at *
    omega
  have pair := estimates p V sub short room pos
  have cost : pr (fun x => miss H p i (Function.update w i x)) ≤
      2 * pr (fun x => vec (PF p) (bitrow x) ∈ V) := by
    have prev (x) : history H (Function.update w i x) i.val = history H w i.val :=
      history_past _ _ le_rfl _
    simp only [miss,nextRow,space,prev,Function.update_self]
    exact force_bound (history H w i.val) (Sum.inr i) (fun x => vec (PF p) (bitrow x) ∈ V)
  exact ⟨cost.trans (mul_le_mul_of_nonneg_left pair.1 (by norm_num)),
    cost.trans (mul_le_mul_of_nonneg_left pair.2 (by norm_num))⟩

structure RangeOK (n k T : ℕ) : Prop where
  positive : 0 < k
  small : k ≤ n
  grow : 1000000*k^2 ≤ T
  low : T^4 ≤ n
  high : n ≤ (2*T)^4

lemma RangeOK.big (r : RangeOK n k T) : (1000000:ℝ) ≤ T := by
  have pos := r.positive
  have : 1 ≤ k^2 := Nat.one_le_pow _ _ pos
  exact_mod_cast (show 1000000 ≤ T by have := r.grow; omega)

lemma RangeOK.pos (r : RangeOK n k T) : 0 < (T:ℝ) := by linarith [r.big]

lemma RangeOK.columns (r : RangeOK n k T) : 1000000*(k:ℝ) ≤ T := by
  have a : k ≤ k^2 := by nlinarith [r.positive]
  exact_mod_cast ((Nat.mul_le_mul_left 1000000 a).trans r.grow)

lemma RangeOK.support (r : RangeOK n k T) : (T:ℝ)^4 ≤ 10000*Flip.m n := by
  exact_mod_cast (r.low.trans (show n ≤ 10000*Flip.m n by unfold Flip.m; omega))

lemma RangeOK.gaussian (r : RangeOK n k T) (p : Nat.Primes) (hp : p.val ≤ T) :
    exp (-2*(Flip.m n:ℝ)/(p.val:ℝ)^2) ≤ 1/(T:ℝ)^3 := by
  have pt := r.pos
  have pp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have le : (p.val:ℝ)^2 ≤ (T:ℝ)^2 := by gcongr
  have lg : 3*log T * (p.val:ℝ)^2 ≤ 2*Flip.m n := by
    calc
      _ ≤ 3*(T:ℝ)*(T:ℝ)^2 := mul_le_mul (by linarith [log_le_sub_one_of_pos pt])
        le (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right r.big (by positivity : 0 ≤ (T:ℝ)^3)
        nlinarith only [r.support,h,pow_nonneg pt.le 3]
  rw [←exp_log (by positivity : (0:ℝ) < (T:ℝ)^3),one_div,←exp_neg,exp_le_exp,
    log_pow,div_le_iff₀ (by positivity)]
  push_cast
  linarith

lemma RangeOK.root (r : RangeOK n k T) : 4*(T:ℝ) ≤ √(Flip.m n:ℝ) := by
  rw [le_sqrt (by positivity) (by positivity)]
  have t : (160000:ℝ) ≤ (T:ℝ)^2 := by nlinarith [r.big]
  nlinarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (T:ℝ)),r.support]

lemma RangeOK.small_test (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) {i : Fin k}
    (hi : i.val < early k L) (p : Nat.Primes) (hp : p.val ≤ T) (w : Seeds X k) :
    pr (fun x => miss H p i (Function.update w i x)) ≤
      (1/2:ℝ)^(early k L-i.val) / 1024 * (1/(p.val:ℝ))^2 + 2/(T:ℝ)^3 := by
  apply (estimates_at short (by unfold Flip.m; omega) hi p w).1.trans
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

lemma RangeOK.large_test (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) {i : Fin k}
    (hi : i.val < early k L) (p : Nat.Primes) (hp : T < p.val) (w : Seeds X k) :
    pr (fun x => miss H p i (Function.update w i x)) ≤ 4/(T:ℝ) := by
  apply (estimates_at short (by unfold Flip.m; omega) hi p w).2.trans
  have a := one_div_le_one_div_of_le r.pos (show (T:ℝ) ≤ p.val by exact_mod_cast hp.le)
  have pt := r.pos
  have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) (by positivity) r.root
  have d : 4/(4*(T:ℝ)) = 1/(T:ℝ) := by field_simp
  rw [d] at b
  rw [← mul_one_div (4:ℝ) (T:ℝ)]
  linarith only [a,b]

end
end BD.Fair
