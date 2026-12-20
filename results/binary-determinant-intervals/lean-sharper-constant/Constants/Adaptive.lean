import Constants.Favor

/-! A determinant-weighted prefix construction. Inflation of the
rank gauge is paid locally, independent of the total determinant drift. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {z : ℝ} {A : Square n} {s : Finset (Fin n)} {i : Fin n}

theorem tilt_step [NeZero n] (hz : 1 ≤ z) (b : Binary A) (nz : A.det ≠ 0)
    (hi : i ∉ s) (size : s.card ≤ i.val)
    (r : Rate) {U V : ℝ} (v : 1 ≤ V) (room : gauge z t A s ≤ U)
    (q : (z-1)*(1-r.a)^width t i ≤ (1-2*r.a)*(V-1)) :
    ∃ B : Square n, Binary B ∧
      (1-2*r.a)*V*(vol A*(U-gauge z t A s)) ≤
        vol B*(V*U-gauge z t B (insert i s)) := by
  let F := detAt A i
  obtain ⟨x,bx,best⟩ := line_best F
  have large : vol A ≤ |F x| := by
    have e : F (A i) = (A.det:ℝ) := by simp [F,detAt]
    have w := best (A i) (b i)
    rw [e] at w
    exact w
  let C (w : Mask n) := A.updateRow i (trial x w)
  let μ := (coin r).iid (Fin n)
  have g := gauge_nn hz t A s
  have cost := (price_expect hz b size t x bx r).trans (mul_le_mul_of_nonneg_right q g)
  have wh := sub_nonneg.mpr r.half
  obtain ⟨w,good⟩ := score_exists (μ:=μ) (val:=fun w => vol (C w))
    (new:=fun w => gauge z t (C w) (insert i s))
    (abs_nonneg _) wh g room v (line_paid r F x bx best)
    (fun w => best _ (trial_bit bx w)) (fun w => abs_nonneg _)
    (fun w => price_nn hz _ _ _ (trial x w)) (fun w => gauge_step hz nz hi t _) cost
  exact ⟨C w,update_bit b (trial_bit bx w) i,(mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right large (sub_nonneg.mpr room))
    (mul_nonneg wh (zero_le_one.trans v))).trans good⟩

def fund (u : Fin n → ℝ) (s : Finset (Fin n)) := (n:ℝ)*exp (∑ i ∈ s, u i)
def retained (r : Fin n → Rate) (s : Finset (Fin n)) :=
  ∏ i ∈ s, (1-2*(r i).a)

theorem adaptive_prefix [NeZero n] (hz : 1 ≤ z) (r : Fin n → Rate)
    (hr : ∀ i, 0 < 1-2*(r i).a)
    (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (q : ∀ i, (z-1)*(1-(r i).a)^width t i ≤ (1-2*(r i).a)*(exp (u i)-1))
    (s : Finset (Fin n)) :
    ∃ A : Square n, Binary A ∧ retained r s * (M n:ℝ)/2 * fund u s ≤
      vol A*(fund u s - gauge z t A s) := by
  induction s using Finset.induction_on_max with
  | h0 =>
    obtain ⟨A,b,h⟩ := maximizer n
    exact ⟨A,b,by simp [retained,fund,gauge,stake,countAt,meter,vol_cast,h];ring_nf;exact le_rfl⟩
  | step i s lt ih =>
    obtain ⟨A,b,big⟩ := ih
    have hi : i ∉ s := fun hh => (lt i hh).false
    have size : s.card ≤ i.val :=
      (card_le_card (show s ⊆ Iio i from fun j hj => mem_Iio.mpr (lt j hj))).trans (Fin.card_Iio i).le
    have p : 0 < retained r s := prod_pos fun i _ => hr i
    have h : 0 < vol A * (fund u s - gauge z t A s) := by
      have := M_pos n
      have f : 0 < fund u s := by have := NeZero.pos n;unfold fund;positivity
      exact lt_of_lt_of_le (by positivity) big
    have nz : A.det ≠ 0 := by intro e;rw [vol,e,Int.cast_zero,abs_zero,zero_mul] at h;exact h.false
    have good : gauge z t A s ≤ fund u s := by
      by_contra! no
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr no.le))
    obtain ⟨B,bb,score⟩ :=
      tilt_step hz b nz hi size (r i) (one_le_exp_iff.mpr (hu i)) good (q i)
    refine ⟨B,bb,?_⟩
    have f : fund u (insert i s) = exp (u i)*fund u s := by
      rw [fund,fund,sum_insert hi,exp_add];ring
    rw [f]
    apply le_trans _ score
    apply le_trans _ (mul_le_mul_of_nonneg_left big (mul_nonneg (hr i).le (exp_pos _).le))
    unfold retained;rw [prod_insert hi];exact le_of_eq (by ring)

theorem adaptive (hn : 2 ≤ n) (hz : 1 ≤ z) (r : Fin n → Rate)
    (hr : ∀ i, 0 < 1-2*(r i).a)
    (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (q : ∀ i, (z-1)*(1-(r i).a)^width t i ≤ (1-2*(r i).a)*(exp (u i)-1))
    (bill : fund u univ ≤ z^t) :
    ∃ A : Square n, Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      retained r univ * (M n:ℝ)/2 ≤ vol A := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨A,b,big⟩ := adaptive_prefix hz r hr u hu q univ
  have f : 0 < fund u univ := by unfold fund;positivity
  have h : 0 < vol A * (fund u univ - gauge z t A univ) := by
    have p : 0 < retained r univ := prod_pos fun i _ => hr i
    have := M_pos n
    exact lt_of_lt_of_le (by positivity) big
  have nz : A.det ≠ 0 := by intro e;rw [vol,e,Int.cast_zero,abs_zero,zero_mul] at h;exact h.false
  have good : gauge z t A univ < fund u univ := by
    by_contra! no
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr no))
  exact ⟨A,b,nz,gauge_finish hn nz hz (good.trans_le bill),
    le_of_mul_le_mul_right (big.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (gauge_nn hz _ _ _)) (abs_nonneg _))) f⟩

end
end BD.Optim.Flex
