import Constants.RowDebt

/-! Local determinant-weighted choice with a prime-dependent row cost. -/
namespace BD.Optim.Coupled
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex Amplify
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w N C a k d t j : ℕ} {u v : ℕ → ℝ} {F G : Table}
    {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
    {Z R S U V : ℝ}

lemma charge_le (h : Fair F) (w : ℕ) (r : Rate) (j d : ℕ) :
    blend (secondRisk r (w+d)) (F j d) (F j (d+1)) ≤ parent w r F j d := by
  rcases Nat.eq_zero_or_pos d with rfl|u
  · apply le_trans _ (lift_more _ _ (h.mono j) 0)
    rw [zero_add,←h.start]
    unfold blend;exact le_of_eq (by ring)
  exact (lift_eq w r _ u).ge

theorem single [NeZero n] (h : Fair F) (b : Binary A) (nz : A.det ≠ 0) (hn : n≤N)
    (hi : i ∉ s) (size : s.card+w=n) (p : 0 < 1-2*r.a)
    (room : debt N C A s (parent w r F) ≤ U) :
    ∃ B : Square n, Binary B ∧
      (1-2*r.a)*(vol A*(U-debt N C A s (parent w r F))) ≤
        vol B*(U-debt N C B (insert i s) F) := by
  let D := detAt A i
  let μ := (coin r).iid (Fin n)
  let x (z : Mask n) := trial (best D) z
  let B (z : Mask n) := A.updateRow i (x z)
  let V (z : Mask n) := vol (B z)
  have pay : (1-2*r.a)*vol A ≤ μ.E V := by
    have e : D (A i) = (A.det:ℝ) := by simp [D,detAt]
    have cmp := optimal D (A i) (b i)
    rw [e] at cmp
    exact (mul_le_mul_of_nonneg_left cmp p.le).trans (Amplify.line_paid _ _ _ (best_bits D) (optimal D))
  have m : 0 ≤ μ.E V := (mul_nonneg p.le (abs_nonneg _)).trans pay
  have cmp (q : Nat.Primes) (_ : q ∈ divisors A.det) :
      μ.E (fun z => V z * after C A s F q (x z)) ≤
        μ.E V * ticket C (parent w r F) q (arrears A s q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (charge_le h w r _ _) m)
    have dim : finrank (PF q) (rows (PF q) A s)+(w+arrears A s q) ≤ Fintype.card (Fin n) := by
      have u := rows_rank_le (K:=PF q) A s
      rw [Fintype.card_fin];unfold arrears countAt;omega
    exact price_bound μ V (fun z => vec (PF q) (x z) ∈ rows (PF q) A s)
      (h.mono _ (Nat.le_succ _)) (line_bound r (by linarith) D _ _ _ dim)
  obtain ⟨z,g⟩ := Amplify.weighted_choice μ V (divisors A.det) (fun q z => after C A s F q (x z))
    (fun q => ticket C (parent w r F) q (arrears A s q)) (U-uninsured N C A (parent w r F)) cmp
  rw [sub_sub,←debt] at g
  refine ⟨B z,update_bit b (trial_bit (best_bits D) z) i,?_⟩
  rw [←mul_assoc]
  apply ((mul_le_mul_of_nonneg_right pay (sub_nonneg.mpr room)).trans g).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sub_sub]
  exact sub_le_sub_left ((debt_step C N h nz hi (x z)).trans
    (add_le_add (spare w C r b hn h) le_rfl)) U

end
end BD.Optim.Coupled
