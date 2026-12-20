import Proof.Chance

/-! Exact conditioning on a nonempty finite acceptance set. One uniform
seed supplies a uniform point in any acceptance set chosen from prior data.
An involution proves the conditional law even when the tested event is empty. -/
namespace BD.Distance
open Finset
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

abbrev Pool (s : Finset Ω) := {w : Ω // w ∈ s ∨ s = ∅}
abbrev Picks (Ω : Type) := (s : Finset Ω) → Pool s

instance (s : Finset Ω) : Nonempty (Pool s) := by
  rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨⟨Classical.arbitrary _,Or.inr e⟩⟩
  exact ⟨⟨x,Or.inl hx⟩⟩

omit [Fintype Ω] [Nonempty Ω] in
lemma pick_mem {s : Finset Ω} (hs : s.Nonempty) (w : Picks Ω) : (w s).val ∈ s :=
  (w s).property.resolve_right hs.ne_empty

variable [DecidableEq Ω]

def exchange (s : Finset Ω) (z : Picks Ω × Ω) : Picks Ω × Ω :=
  if h : z.2 ∈ s then (Function.update z.1 s ⟨z.2,Or.inl h⟩,(z.1 s).val) else z

omit [Fintype Ω] [Nonempty Ω] in
lemma exchange_twice {s : Finset Ω} (hs : s.Nonempty) : Function.Involutive (exchange s) := by
  rintro ⟨w,x⟩
  by_cases hx : x ∈ s
  · have u := pick_mem hs w
    have e : (⟨(w s).val,Or.inl u⟩ : Pool s) = w s := Subtype.ext rfl
    simp only [exchange,dif_pos hx,dif_pos u,e,Function.update_self,
      Function.update_idem,Function.update_eq_self]
  simp [exchange,hx]

lemma exchange_law {s : Finset Ω} (hs : s.Nonempty) (Q : Ω → Prop) :
    pr (fun w : Picks Ω => Q (w s).val) * pr (fun x => x ∈ s) =
      pr (fun x => x ∈ s ∧ Q x) := by
  let e : (Picks Ω × Ω) ≃ (Picks Ω × Ω) :=
    ⟨exchange s,exchange s,exchange_twice hs,exchange_twice hs⟩
  have inv := Fintype.expect_equiv e
    (fun z => flag (Q (z.1 s).val) * flag (z.2 ∈ s))
    (fun z => flag (z.2 ∈ s ∧ Q z.2)) (by
      rintro ⟨w,x⟩
      change flag (Q (w s).val) * flag (x ∈ s) =
        flag ((exchange s (w,x)).2 ∈ s ∧ Q (exchange s (w,x)).2)
      by_cases hx : x ∈ s
      · simp [exchange,hx,pick_mem hs w]
      simp [exchange,hx])
  rw [avg_prod,avg_prod] at inv
  simp only [←mul_expect,←expect_mul,Fintype.expect_const] at inv
  exact inv

def conditional (P : Ω → Prop) (w : Picks Ω) := (w (univ.filter P)).val

omit [Nonempty Ω] [DecidableEq Ω] in
lemma accepts {P : Ω → Prop} (h : 0 < pr P) : (univ.filter P).Nonempty := by
  by_contra no
  exact h.ne' (pr_false (fun x hx => no ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))

omit [Nonempty Ω] [DecidableEq Ω] in
lemma conditional_ok {P : Ω → Prop} (h : 0 < pr P) (w : Picks Ω) : P (conditional P w) :=
  (mem_filter.mp (pick_mem (accepts h) w)).2

theorem conditional_law {P : Ω → Prop} (h : 0 < pr P) (Q : Ω → Prop) :
    pr (fun w => Q (conditional P w)) = pr (fun x => P x ∧ Q x) / pr P := by
  apply (eq_div_iff h.ne').mpr
  simpa only [conditional,mem_filter,mem_univ,true_and] using exchange_law (accepts h) Q

theorem conditional_cost {P : Ω → Prop} (h : 1/12 ≤ pr P) (Q : Ω → Prop) :
    pr (fun w => Q (conditional P w)) ≤ 12 * pr Q := by
  have pos : 0 < pr P := (by norm_num : (0:ℝ)<1/12).trans_le h
  rw [conditional_law pos,div_le_iff₀ pos]
  apply le_trans (pr_mono (Q:=Q) (fun _ hw => hw.2))
  linarith only [mul_le_mul_of_nonneg_left h (pr_nn Q)]

end
end BD.Distance
