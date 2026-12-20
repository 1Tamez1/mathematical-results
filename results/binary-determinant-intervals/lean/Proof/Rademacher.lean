import Proof.Refresh

/-! A weak Khintchine inequality from the second and fourth moments.
Only a positive absolute constant is needed in the sign-border argument. -/
namespace BD
open Real Matrix Finset
open scoped Classical BigOperators
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def spin (b : Bool) : ℝ := if b then 1 else -1

def signedSum (x : X → ℝ) (s : Finset X) (w : X → Bool) :=
  ∑ i ∈ s, x i * spin (w i)

omit [Fintype X] in
lemma signed_insert (x : X → ℝ) {s : Finset X} {i : X} (hi : i ∉ s)
    (w : X → Bool) (b : Bool) :
    signedSum x (insert i s) (Function.update w i b) = x i * spin b + signedSum x s w := by
  rw [signedSum,sum_insert hi,Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem signed_moments (x : X → ℝ) (s : Finset X) :
    (𝔼 w, signedSum x s w ^ 2) = ∑ i ∈ s, x i ^ 2 ∧
    (𝔼 w, signedSum x s w ^ 4) ≤ 3 * (∑ i ∈ s, x i ^ 2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [signedSum]
  | @insert i s hi ih =>
    have u (w : X → Bool) :
        (𝔼 b, signedSum x (insert i s) (Function.update w i b) ^ 2) =
          x i^2 + signedSum x s w ^ 2 := by
      simp only [avg_bool,signed_insert x hi,spin,↓reduceIte,Bool.false_eq_true]
      ring
    have v (w : X → Bool) :
        (𝔼 b, signedSum x (insert i s) (Function.update w i b) ^ 4) =
          x i^4 + 6*x i^2 * signedSum x s w ^ 2 + signedSum x s w ^ 4 := by
      simp only [avg_bool,signed_insert x hi,spin,↓reduceIte,Bool.false_eq_true]
      ring
    constructor
    · rw [resample i]
      simp only [u,expect_add_distrib,Fintype.expect_const,ih.1,sum_insert hi]
    rw [resample i]
    simp only [v,expect_add_distrib,Fintype.expect_const,←mul_expect,ih.1,sum_insert hi]
    nlinarith only [ih.2,sq_nonneg (x i ^ 2)]

lemma fourth_truncation (x T : ℝ) (ht : 0 ≤ T) :
    12*T^2*x^2 ≤ 16*T^3*|x| + x^4 := by
  have fact : 16*T^3*|x| + x^4 - 12*T^2*x^2 =
      |x| * (|x|-2*T)^2 * (|x|+4*T) := by
    calc
      _ = 16*T^3*|x| + |x|^4 - 12*T^2*|x|^2 := by rw [sq_abs,show |x|^4 = x^4 by rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]]
      _ = _ := by ring
  exact sub_nonneg.mp (fact.symm ▸ (by positivity : 0 ≤ |x| * (|x|-2*T)^2 * (|x|+4*T)))

theorem khintchine (x : X → ℝ) (p : 0 < ∑ i, x i ^ 2) :
    (9:ℝ)/16 * √(∑ i, x i ^ 2) ≤ 𝔼 w : X → Bool, |x ⬝ᵥ (spin ∘ w)| := by
  let T := √(∑ i, x i^2)
  have ht : 0 < T := sqrt_pos.2 p
  have h := expect_le_expect (s:=univ) (fun w _ => fourth_truncation (signedSum x univ w) T ht.le)
  rw [expect_add_distrib,←mul_expect,←mul_expect] at h
  obtain ⟨u,v⟩ := signed_moments x univ
  have e : T^2 = ∑ i, x i^2 := sq_sqrt p.le
  rw [u,←e] at h
  rw [←e] at v
  change 9/16*T ≤ 𝔼 w, |signedSum x univ w|
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*T^3)
  linarith only [h,v]

end
end BD
