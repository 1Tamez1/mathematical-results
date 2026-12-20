import Constants.LedgerStep

/-! Composition over all remaining rows. A certificate for a longer
horizon can be used without charge at any shorter horizon. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w t : ℕ} {u v : ℕ → ℝ} {C : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
variable {S R R' : ℝ}

structure Portfolio (t w : ℕ) (u : ℕ → ℝ) (C S R : ℝ) : Prop where
  good : ScalePrice u
  nn : 0 ≤ R
  produce : ∀ {n : ℕ} [NeZero n] (s : Finset (Fin n)) (A : Square n),
    Binary A → A.det ≠ 0 → n ≤ s.card+w → ledger u A s < C →
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ deficiency B t ∧
      R*(vol A*(C-ledger u A s)) ≤ S*(vol B*C)

theorem Portfolio.done (hv : ScalePrice v) (tail : C ≤ v (t+1)) (h : 0 ≤ S) :
    Portfolio t 0 v C S S := by
  refine ⟨hv,h,?_⟩
  intro n _ s A b nz len room
  have full : s = univ := eq_univ_of_card s
    (by have := card_le_univ s;rw [Fintype.card_fin] at this ⊢;omega)
  subst s
  exact ⟨A,b,nz,ledger_done b nz hv tail room,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ (ledger_nn hv A univ)) (abs_nonneg _)) h⟩

lemma positive_score (a : A.det ≠ 0) (room : ledger u A s < C) :
    0 < vol A*(C-ledger u A s) :=
  mul_pos (abs_pos.mpr (by exact_mod_cast a)) (sub_pos.mpr room)

theorem Portfolio.extend (next : Portfolio t w v C S R) (hu : ScalePrice u)
    (step : Transition (w+1) u v r) (pos : 0 ≤ R') (le : R' ≤ R*(1-2*r.a)) :
    Portfolio t (w+1) u C S R' := by
  refine ⟨hu,pos,?_⟩
  intro n _ s A b nz len room
  have base := positive_score nz room
  by_cases skip : n ≤ s.card+w
  · have cmp := ledger_mono b step.more s
    obtain ⟨B,hb,d,df,volb⟩ := next.produce s A b nz skip (cmp.trans_lt room)
    have rr : R' ≤ R := le.trans (mul_le_of_le_one_right next.nn (by linarith [r.pos]))
    exact ⟨B,hb,d,df,(mul_le_mul rr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left cmp C) (abs_nonneg _)) base.le next.nn).trans volb⟩
  have less : s ≠ univ := by
    intro e;rw [e,card_univ,Fintype.card_fin] at skip;omega
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h
    exact less (eq_univ_of_forall h)
  obtain ⟨B,hb,volb⟩ := backward_row next.good b nz hi (by omega) step room.le
  have paid := (mul_pos step.pos base).trans_le volb
  have d : B.det ≠ 0 := by
    intro e;rw [vol,e,Int.cast_zero,abs_zero,zero_mul] at paid;exact paid.false
  have good : ledger v B (insert i s) < C := by
    by_contra! no
    exact paid.not_ge (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr no))
  obtain ⟨T,bt,dt,df,vt⟩ := next.produce (insert i s) B hb d
    (by rw [card_insert_of_notMem hi];omega) good
  refine ⟨T,bt,dt,df,?_⟩
  apply (mul_le_mul_of_nonneg_right le base.le).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left volb next.nn).trans vt

theorem Portfolio.start [NeZero n] (book : Portfolio t w v C S R) (size : n ≤ w)
    (room : (n:ℝ)*v 0 < 2*C) :
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ deficiency B t ∧
      R*((M n:ℝ)*(2*C-n*v 0)) ≤ S*(vol B*(2*C)) := by
  obtain ⟨A,b,h⟩ := maximizer n
  have nz : A.det ≠ 0 := by
    intro e; have u := one_le_M n;rw [e,Int.natAbs_zero] at h;omega
  have em : ledger v A ∅ = (n:ℝ)/2*v 0 := by simp [ledger,arrears]
  obtain ⟨B,hb,d,df,volb⟩ := book.produce ∅ A b nz (by simpa) (by rw [em];linarith)
  rw [vol_cast,h,em] at volb
  exact ⟨B,hb,d,df,by linarith only [volb]⟩

end
end BD.Optim.Flex
