import Constants.RowChoice

/-! A scalar upper table for the aggregate suffices. All individual
prime prices are still used in the row choices. -/
namespace BD.Optim.Coupled
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex Amplify
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w N C a k d t j : ℕ} {u v : ℕ → ℝ} {F G : Table}
    {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
    {Z R S U V : ℝ}

def Bound (N C : ℕ) (Z V : ℝ) (u : ℕ → ℝ) (G : Table) :=
  ∀ d, totalPrice N C (fun j => G j d) + Z ≤ V*u d

lemma transition_upper (step : Transition w u v r) (good : ScalePrice v)
    (hd : 1 ≤ d) :
    blend (secondRisk r (w+d)) (v d) (v (d+1)) ≤ u d := by
  have p := step.pos
  have b := step.pay d hd
  have c := mul_le_mul_of_nonneg_right
    (show secondRisk r (w+d) ≤ (1-r.a)^(w+d)/(1-2*r.a) from min_le_right _ _)
    (sub_nonneg.mpr (good.mono (Nat.le_succ d)))
  have g : (1-r.a)^(w+d)/(1-2*r.a)*(v (d+1)-v d) ≤ u d - v d := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p,mul_comm (u d-v d),mul_comm]
    exact b
  unfold blend
  linarith only [c,g]

lemma Bound.pre (h : Bound N C Z V v G) (step : Transition w u v r)
    (good : ScalePrice v) (next : ScalePrice u) (vp : 0 ≤ V) :
    Bound N C Z V u (parent w r G) := by
  intro i
  let d := max 1 i
  let p := secondRisk r (w+d)
  have pd : 1 ≤ d := le_max_left _ _
  have e : u i = u d := by
    cases i with
    | zero => exact next.flat
    | succ i => exact congrArg u (max_eq_right (by omega : 1 ≤ i+1)).symm
  unfold parent liftPrice
  dsimp only
  rw [total_blend,blend_add,e]
  apply (blend_inc (second_nn _ _) (second_le _ _) (h d) (h (d+1))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (transition_upper step good pd) vp)
  exact le_of_eq (by unfold blend;ring)

structure Program (N C w : ℕ) (u : ℕ → ℝ) (Z V S R : ℝ) (F : Table) : Prop where
  good : ScalePrice u
  nn : 0 ≤ R
  vp : 0 ≤ V
  run : ∃ G : Table, Fair G ∧ Bound N C Z V u G ∧
    ∀ {n : ℕ} [NeZero n] (s : Finset (Fin n)) (A : Square n),
      Binary A → A.det ≠ 0 → n ≤ N → n ≤ s.card+w →
      debt N C A s G < scoreBase-Z →
      ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ potential N C B F < scoreBase-Z ∧
        R*(vol A*(scoreBase-Z-debt N C A s G)) ≤
        S*(vol B*(scoreBase-Z-potential N C B F))

lemma begin_at (good : ScalePrice v) (h : Fair F) (z : Bound N C Z V v F)
    (sp : 0 ≤ S) (vp : 0 ≤ V) : Program N C 0 v Z V S S F := by
  refine ⟨good,sp,vp,F,h,z,?_⟩
  intro n _ s A b nz _ len room
  have full : s = univ := eq_univ_of_card s
    (by have := card_le_univ s;rw [Fintype.card_fin] at this ⊢;omega)
  subst s
  rw [debt_end] at room
  exact ⟨A,b,nz,room,by rw [debt_end]⟩

lemma positive (nz : A.det ≠ 0) (room : debt N C A s G < U) :
    0 < vol A*(U-debt N C A s G) :=
  mul_pos (abs_pos.mpr (by exact_mod_cast nz)) (sub_pos.mpr room)

lemma Program.extend {R' : ℝ} (next : Program N C w v Z V S R F) (hu : ScalePrice u)
    (step : Transition (w+1) u v r) (pos : 0 ≤ R') (le : R' ≤ R*(1-2*r.a)) :
    Program N C (w+1) u Z V S R' F := by
  obtain ⟨G,f,p,produce⟩ := next.run
  refine ⟨hu,pos,next.vp,parent (w+1) r G,parent_fair _ _ f,
    p.pre step next.good hu next.vp,?_⟩
  intro n _ s A b nz nn len room
  have base := positive nz room
  by_cases skip : n ≤ s.card+w
  · have cmp := debt_more (s:=s) (w+1) C r b nn f
    obtain ⟨B,hb,d,df,volb⟩ := produce s A b nz nn skip (cmp.trans_lt room)
    have rr : R' ≤ R := le.trans (mul_le_of_le_one_right next.nn (by linarith [r.pos]))
    exact ⟨B,hb,d,df,(mul_le_mul rr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left cmp _) (abs_nonneg _)) base.le next.nn).trans volb⟩
  have less : s ≠ univ := by
    intro e;rw [e,card_univ,Fintype.card_fin] at skip;omega
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h
    exact less (eq_univ_of_forall h)
  obtain ⟨B,hb,volb⟩ := single f b nz nn hi (by omega) step.pos room.le
  have paid := (mul_pos step.pos base).trans_le volb
  have d : B.det ≠ 0 := by
    intro e;rw [vol,e,Int.cast_zero,abs_zero,zero_mul] at paid;exact paid.false
  have good := (payoff_positive (abs_nonneg _) paid).2
  obtain ⟨T,bt,dt,df,vt⟩ := produce (insert i s) B hb d nn
    (by rw [card_insert_of_notMem hi];omega) good
  refine ⟨T,bt,dt,df,?_⟩
  apply (mul_le_mul_of_nonneg_right le base.le).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left volb next.nn).trans vt

end
end BD.Optim.Coupled
