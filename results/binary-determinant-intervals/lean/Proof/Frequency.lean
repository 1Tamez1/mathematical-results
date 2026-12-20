import Proof.Chance

/-! Lower probability bounds for uniform samples. -/
namespace BD
open Finset
open scoped Classical BigOperators
noncomputable section

variable {I : Type} [Fintype I]

lemma pr_compl [Nonempty I] (P : I → Prop) :
    pr (fun x => ¬P x) = 1 - pr P := by
  rw [eq_sub_iff_add_eq,pr,pr,←expect_add_distrib,←Fintype.expect_const (ι:=I) 1]
  apply expect_congr rfl
  intro i _
  by_cases a : P i <;> simp [flag,a]

lemma pr_exists_pos {P : I → Prop} (p : 0 < pr P) : ∃ x, P x := by
  by_contra! h
  exact p.ne' (pr_false h)

lemma pr_good [Nonempty I] {P Q : I → Prop}
    (p : pr P ≤ 15/16) (g : ∀ x, ¬P x → Q x) : 1/16 ≤ pr Q := by
  have t := pr_mono g
  rw [pr_compl] at t
  linarith

lemma weighted_frequency [Nonempty I] (bad : I → Prop) (cost : I → ℝ)
    (hb : pr bad ≤ 7/8) (hn : ∀ w, 0 ≤ cost w) :
    1/16 ≤ pr (fun w => ¬bad w ∧ cost w ≤ 16 * (𝔼 v, cost v)) := by
  let c := 𝔼 v, cost v
  have nc : 0 ≤ c := expect_nonneg fun v _ => hn v
  let over := fun w => 16*c < cost w
  have ho : pr over ≤ 1/16 := by
    by_cases z : c = 0
    · have h : cost = 0 := (Fintype.expect_eq_zero_iff_of_nonneg hn).mp z
      rw [pr_false (fun _ hw => by unfold over at hw; rw [z,h] at hw; simp at hw)]
      norm_num
    have e : pr over * (16*c) ≤ c := by
      rw [pr,expect_mul]
      apply expect_le_expect
      intro w _
      by_cases hw : over w
      · rw [flag_of _ hw,one_mul]
        exact le_of_lt hw
      rw [flag_not _ hw,zero_mul]
      exact hn w
    have cp : 0 < c := nc.lt_of_ne (Ne.symm z)
    apply le_of_mul_le_mul_right _ cp
    linarith
  apply pr_good ((pr_or bad over).trans (by linarith))
  intro x h
  exact ⟨fun v => h (Or.inl v),le_of_not_gt fun v => h (Or.inr v)⟩

end
end BD
