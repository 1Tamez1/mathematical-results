import Constants.GaugeStep

/-! Locally maximize the current row before perturbing it. Compare
the expected volume with the very same local maximum which bounds
the price of the bad outcomes. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {z : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n}

theorem line_best (F : (Fin n → ℤ) →+ ℝ) :
    ∃ x, (∀ j, Bit (x j)) ∧ ∀ y, (∀ j, Bit (y j)) → |F y| ≤ |F x| := by
  let row (w : Fin n → Bool) (j : Fin n) : ℤ := if w j then 1 else 0
  obtain ⟨w,_,best⟩ := exists_max_image univ (fun w => |F (row w)|) univ_nonempty
  refine ⟨row w,fun j => ?_,fun y by' => ?_⟩
  · unfold row;split
    · exact one_bit
    exact zero_bit
  let v (j) := decide (y j=1)
  have e : y = row v := by
    ext j; rcases by' j with h|h <;> simp [h,row,v]
  rw [e];exact best v (mem_univ _)

theorem line_paid [NeZero n] (r : Rate) (F : (Fin n → ℤ) →+ ℝ)
    (x : Fin n → ℤ) (b : ∀ j, Bit (x j))
    (best : ∀ y, (∀ j, Bit (y j)) → |F y| ≤ |F x|) :
    (1-2*r.a)*|F x| ≤ ((coin r).iid (Fin n)).E (fun w => |F (trial x w)|) := by
  have cmp : |F (1-x)| ≤ |F x| := best _ (by
    intro j;rcases b j with h|h <;> simp [Bit,h])
  let μ := (coin r).iid (Fin n)
  have lo (G : (Fin n → ℤ) →+ ℝ) (u : |G (1-x)| ≤ G x) :
      (1-2*r.a)*G x ≤ μ.E (fun w => |G (trial x w)|) := by
    apply le_trans _ (μ.mono (f:=fun w => G (trial x w)) (fun w => le_abs_self _))
    rw [line_drift r]
    apply le_add_of_nonneg_right
    apply mul_nonneg r.pos
    rw [map_sub] at u
    linarith [(abs_le.mp u).1]
  rcases le_total 0 (F x) with h|h
  · rw [abs_of_nonneg h] at cmp ⊢
    exact lo F cmp
  rw [abs_of_nonpos h] at cmp ⊢
  simpa only [AddMonoidHom.neg_apply,abs_neg] using
    lo (-F) (by simpa only [AddMonoidHom.neg_apply,abs_neg])

lemma update_bit (b : Binary A) {x : Fin n → ℤ} (bx : ∀ j, Bit (x j)) (i : Fin n) :
    Binary (A.updateRow i x) := by
  intro j l
  by_cases e : j = i
  · rw [e,updateRow_self];exact bx l
  rw [updateRow_ne e];exact b _ _

section
variable {Ω : Type} [Fintype Ω] {D h G U V : ℝ} {μ : Law Ω}
  {val new charge : Ω → ℝ}

theorem score_exists [Nonempty Ω]
    (hd : 0 ≤ D) (_hh : 0 ≤ h) (g : 0 ≤ G) (room : G ≤ U) (v : 1 ≤ V)
    (mean : h*D ≤ μ.E val) (maxi : ∀ w, val w ≤ D) (pos : ∀ w, 0 ≤ val w)
    (ps : ∀ w, 0 ≤ charge w) (step : ∀ w, new w ≤ G + charge w)
    (cost : μ.E charge ≤ h*(V-1)*G) :
    ∃ w, h*V*(D*(U-G)) ≤ val w*(V*U-new w) := by
  let W := V*U-G
  have wn : 0 ≤ W := sub_nonneg.mpr (room.trans (le_mul_of_one_le_left (g.trans room) v))
  let score w := val w*(V*U-new w)
  have base : h*V*(D*(U-G)) + D*μ.E charge ≤ W*μ.E val := by
    apply le_trans _ (mul_le_mul_of_nonneg_left mean wn)
    unfold W
    linarith only [mul_le_mul_of_nonneg_left cost hd]
  rw [←μ.factor,←μ.factor] at base
  have e : μ.E (fun w => W*val w) ≤ μ.E score + μ.E (fun w => D*charge w) := by
    rw [←μ.add]
    apply μ.mono
    intro w
    unfold W score
    linarith only [mul_le_mul_of_nonneg_left (step w) (pos w),
      mul_le_mul_of_nonneg_right (maxi w) (ps w)]
  have paid := le_of_add_le_add_right (base.trans e)
  obtain ⟨w,_,top⟩ := exists_max_image univ score univ_nonempty
  exact ⟨w,paid.trans ((μ.mono (g:=fun _ => score w)
    (fun a => top a (mem_univ _))).trans (μ.const _).le)⟩
end

end
end BD.Optim.Flex
