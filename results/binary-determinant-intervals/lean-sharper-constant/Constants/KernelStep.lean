import Constants.Game

/-! The three-point transition. Either successful line prevents an
increase. Two successes force a decrease. With no success, increasing
still requires an exceptional corner residue. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {d e T L Z G J N C R : ℕ}

def mix (x y z l m h : ℝ) :=
  l + (x+y-x*y)*(m-l) + x*y*(z*(h-m))

lemma mix_bound {x y z q l m h : ℝ}
    (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z)
    (ux : x ≤ q) (uy : y ≤ q) (uq : q ≤ 1) (lm : l ≤ m) (mh : m ≤ h) :
    mix x y z l m h ≤ mix q q z l m h := by
  have t : x+y-x*y ≤ q+q-q*q := by
    linarith only [mul_le_mul (sub_le_sub_left ux 1) (sub_le_sub_left uy 1)
      (sub_nonneg.mpr uq) (sub_nonneg.mpr (ux.trans uq))]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr lm)))
    (mul_le_mul_of_nonneg_right (mul_le_mul ux uy py (px.trans ux))
      (mul_nonneg pz (sub_nonneg.mpr mh)))

lemma mix_inc {u z l m h v : ℝ} (pu : 0 ≤ u) (uu : u ≤ 1) (pz : 0 ≤ z) (uz : z ≤ 1)
    (lm : l ≤ m) (mh : m ≤ h) (hv : h ≤ v) (d : ℕ) (pd : 0 < d) :
    mix (u^d) (u^d) z l m h ≤ mix (u^(d+1)) (u^(d+1)) z m h v := by
  have dec : u^d*u^d ≤ u^(d+1) := by
    rw [←pow_add]
    exact pow_le_pow_of_le_one pu uu (by omega)
  have bd : u^(d+1) ≤ 1 := pow_le_one₀ pu uu
  have term : u^d*u^d*z ≤ u^(d+1)+u^(d+1)-u^(d+1)*u^(d+1) := by
    nlinarith only [dec,mul_le_of_le_one_right (by positivity : 0 ≤ u^d*u^d) uz,
      mul_le_of_le_one_right (by positivity : 0 ≤ u^(d+1)) bd]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right term (sub_nonneg.mpr mh),
    mul_nonneg (sq_nonneg (1-u^d)) (sub_nonneg.mpr lm),
    mul_nonneg (by positivity : 0 ≤ u^(d+1)*u^(d+1)*z) (sub_nonneg.mpr hv)]

lemma mix_ceiling {u z l m h : ℝ} (uz : z ≤ 1) (lm : l ≤ m) (mh : m ≤ h)
    (pu : 0 ≤ u) (uu : u ≤ 1) : mix u u z l m h ≤ h := by
  have eff : u*u*z ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) uz).trans (mul_le_one₀ uu pu uu)
  unfold mix
  linarith only [mul_nonneg (sq_nonneg (1-u)) (sub_nonneg.mpr lm),
    mul_le_mul_of_nonneg_right eff (sub_nonneg.mpr mh)]

lemma mix_expect {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (P Q : Ω → Prop) (z l m h : ℝ) :
    (𝔼 w : Ω × Ω, mix (flag (P w.1)) (flag (Q w.2)) z l m h) =
      mix (pr P) (pr Q) z l m h := by
  rw [avg_prod]
  simp only [mix,pr,expect_add_distrib,←expect_mul,expect_sub_distrib,
    ←mul_expect,Fintype.expect_const]

variable {r : Rule}

lemma corner_avg [NeZero r.Z] (w : Seed X r) (p : Nat.Primes) {f : Fin r.Z → ℤ}
    (h : Scatters f) (V : ℕ → ℝ) (hv : Monotone V) :
    (𝔼 i, V (defect (move A (r:=r) w (f i)) p)) ≤
      mix (flag (clash r.T A p w.1)) (flag (clash r.T Aᵀ p w.2)) (risk r.Z p.val)
        (V (defect A p - 1)) (V (defect A p)) (V (defect A p+1)) := by
  let x := lineBox w.1
  let y := lineBox w.2
  let P := clash r.T A p w.1
  let Q := clash r.T Aᵀ p w.2
  let d := defect A p
  let inc (i : Fin r.Z) := d < defect (adjoin A x y (f i)) p
  have b : 0 ≤ V (d+1) - V d := sub_nonneg.mpr (hv (Nat.le_succ d))
  by_cases both : P ∧ Q
  · have u (i : Fin r.Z) : V (defect (move A (r:=r) w (f i)) p) ≤
        V d + flag (inc i) * (V (d+1)-V d) := by
      by_cases up : inc i
      · rw [flag_of _ up,one_mul,add_sub_cancel]
        exact hv (defect_adjoin _ _ _ _ _)
      rw [flag_not _ up,zero_mul,add_zero]
      exact hv (le_of_not_gt up)
    apply (expect_le_expect (s:=univ) (fun i _ => u i)).trans
    rw [expect_add_distrib,Fintype.expect_const,←expect_mul]
    have prc := corner_risk A x y p h
    change pr inc ≤ _ at prc
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right prc b)).trans
    change _ ≤ mix (flag P) (flag Q) _ _ _ _
    rw [flag_of _ both.1,flag_of _ both.2]
    unfold mix d;exact le_of_eq (by ring)
  by_cases one : P ∨ Q
  · have t : mix (flag P) (flag Q) (risk r.Z p.val) (V (d-1)) (V d) (V (d+1)) = V d := by
      rcases one with e|e
      · rw [flag_of _ e,flag_not _ (show ¬Q from fun q => both ⟨e,q⟩)]
        unfold mix;ring
      rw [flag_not _ (show ¬P from fun q => both ⟨q,e⟩),flag_of _ e]
      unfold mix;ring
    apply le_trans _ t.ge
    exact expect_le univ_nonempty (fun i _ => hv (defect_either A x y (f i) p both))
  push Not at one
  change _ ≤ mix (flag P) (flag Q) _ _ _ _
  rw [flag_not _ one.1,flag_not _ one.2]
  simp only [mix,zero_mul,sub_zero,add_zero]
  apply expect_le univ_nonempty
  intro i _
  exact hv (Nat.le_sub_one_of_lt (defect_adjoin_two A x y (f i) p one.1 one.2))

end
end BD.Optim.Flex
