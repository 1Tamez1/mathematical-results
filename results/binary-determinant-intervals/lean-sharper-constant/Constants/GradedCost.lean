import Constants.Graded

/-! Explicit joint bill for the graded rates. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {a b k c q z : ℝ}

def energy (t : ℕ) (b c x : ℝ) :=
  2*c + (c+x)^2-c^2 + 2*((c^2+quad c)/floorWidth t) +
    factor3 b*((c^3+cubic c)/(floorWidth t)^2)

lemma energy_le {x y : ℝ} (p : 0 ≤ c) (l : 0 ≤ x) (h : x ≤ y) :
    energy t b c x ≤ energy t b c y := by unfold energy;gcongr

lemma Graded.totals (h : Graded t b c k) (sz : t+1 ≤ n) :
    2 * (∑ i : Fin n, (h.level i).a) +
      2 * (∑ i : Fin n, (h.level i).a^2) +
      factor3 b * (∑ i : Fin n, (h.level i).a^3) ≤
    energy t b c (log (n:ℝ)-log (floorWidth t)) := by
  let r := floorWidth t
  have p := floor_pos t
  have ns : r ≤ n := Nat.cast_le.mpr sz
  have c0 := h.cost
  have a : 0 ≤ amount c r n := c0.trans (amount_ge p ns)
  have f := h.tally sz 1 (U:=potentialOne c r) (fun _ hx => deriv_one hx)
  have g := h.tally sz 2 (U:=potentialTwo c r) (fun _ hx => deriv_two hx)
  have j := h.tally sz 3 (U:=potentialThree c r) (fun _ hx => deriv_three hx)
  have s : potentialTwo c r n ≤ 0 := by
    unfold potentialTwo
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold quad;positivity))
      (by positivity)
  have u : potentialThree c r n ≤ 0 := by
    unfold potentialThree
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold cubic;positivity))
      (by positivity)
  have v : amount c r (floorWidth t) = c := add_sub_cancel_right c _
  have g' : (∑ i : Fin n, (h.level i).a^2) ≤ (c^2+quad c)/r := by
    apply g.trans
    conv_lhs => rhs;rw [potentialTwo,v]
    change r*(c/r)^2 + _ - -quad c/r ≤ _
    have eq : r*(c/r)^2 - -quad c/r = (c^2+quad c)/r := by
      have : 0 < r := p
      field_simp;ring
    linarith only [s,eq]
  have j' : (∑ i : Fin n, (h.level i).a^3) ≤ (c^3+cubic c)/r^2 := by
    apply j.trans
    conv_lhs => rhs;rw [potentialThree,v]
    change r*(c/r)^3 + _ - -cubic c/r^2 ≤ _
    have eq : r*(c/r)^3 - -cubic c/r^2 = (c^3+cubic c)/r^2 := by
      have : 0 < r := p
      field_simp;ring
    linarith only [u,eq]
  simp only [pow_one,mul_div_cancel₀ _ p.ne',potentialOne,v] at f
  apply add_le_add (add_le_add _ (mul_le_mul_of_nonneg_left g' (by norm_num)))
    (mul_le_mul_of_nonneg_left j' (coeff_nn h.cap))
  unfold amount at f;unfold r at f
  linarith only [f]

lemma Graded.determinant (h : Graded t b c k) (sz : t+1 ≤ n) :
    exp (-energy t b c (log (n:ℝ)-log (floorWidth t))) ≤
      retained h.level (univ : Finset (Fin n)) := by
  rw [←log_le_log_iff (exp_pos _) (show 0 < retained h.level (univ : Finset (Fin n)) from
    prod_pos fun i _ => h.positive i),log_exp,retained,log_prod _ _ (fun i _ => (h.positive i).ne')]
  rw [_root_.neg_le,←sum_neg_distrib]
  have d (i : Fin n) : -log (1-2*(h.level i).a) ≤
      2*(h.level i).a+2*(h.level i).a^2+factor3 b*(h.level i).a^3 :=
    log_drift (h.lower i) (h.upper i) h.cap
  apply (sum_le_sum (s:=univ) (fun i _ => d i)).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  exact h.totals sz


theorem graded_square (hn : 2 ≤ n) (size : t+1 ≤ n) (h : Graded t b c k) (p : 0 < q)
    (hz : 1 ≤ z) (atom : log q ≤ c-k*b)
    (risk : log (n:ℝ)+((z-1)*floorWidth t/q)*(1+log (n:ℝ)-log (floorWidth t)) ≤ t*log z) :
    ∃ A : Square n, Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      exp (-energy t b c (log (n:ℝ)-log (floorWidth t))) * (M n:ℝ)/2 ≤ vol A := by
  let r := floorWidth t
  let alpha := (z-1)*r/q
  let u (i : Fin n) := alpha * (1/(width t i:ℝ))
  have pz := sub_nonneg.mpr hz
  have rp : 0 < r := floor_pos _
  have ap : 0 ≤ alpha := by unfold alpha;positivity
  have ep : exp (k*b-c) ≤ 1/q := by
    rw [one_div,←exp_log p,←exp_neg,exp_le_exp];linarith
  have cost (i : Fin n) : (z-1)*(1-(h.level i).a)^width t i ≤
      (1-2*(h.level i).a)*(exp (u i)-1) := by
    apply (mul_le_mul_of_nonneg_left (h.protect i) pz).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (h.positive i).le
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ep
      (div_nonneg rp.le (Nat.cast_nonneg _))) pz).trans
    have d : u i ≤ exp (u i) - 1 := by linarith [add_one_le_exp (u i)]
    convert d using 1
    unfold u alpha r;ring
  have bill : fund u univ ≤ z^t := by
    have pn : (0:ℝ) < n := by positivity
    have zp : 0 < z := by linarith
    rw [fund,←log_le_log_iff (by positivity) (by positivity),
      log_mul pn.ne' (exp_pos _).ne',log_exp,log_pow]
    unfold u
    rw [←mul_sum]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_width size) ap)).trans risk
  obtain ⟨A,bA,nz,df,big⟩ := adaptive hn hz h.level h.positive u
    (fun i => by unfold u;positivity) cost bill
  exact ⟨A,bA,nz,df,(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.determinant size) (by positivity)) (by norm_num)).trans big⟩


end
end BD.Optim.Flex
