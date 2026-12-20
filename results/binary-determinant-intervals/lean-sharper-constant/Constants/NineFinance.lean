import Constants.NineReduce

/-! A short integer test buys all perturbation and suffix losses. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
open Flex
variable {lo W u g r i : ℕ}

def Capacity (lo u W g r i : ℕ) :=
  65536 ≤ lo ∧ 0 < u ∧ u^2 ≤ lo ∧ Ready lo (1024*W) ∧
  (10+(r:ℝ))^2 < 4.58^2*low8 lo i ∧
  1 ≤ 128*(0.0745:ℝ)^20*(0.0745*u)^r*(4*u)*(W:ℝ)^g

lemma forecast (h : Capacity lo u W g r i) (a : lo ≤ n) : 20+r ≤ times n := by
  obtain ⟨hl,_,_,_,test,_⟩ := h
  have hn := hl.trans a
  have b := Fast.base_log hn
  have x := (low8_ok i (show 0 < lo by omega)).trans
    (log_le_log (Fast.npos hl) (show (lo:ℝ) ≤ n by exact_mod_cast a))
  have p : 10+(r:ℝ) < 4.58*√(log (n:ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,sq_sqrt (by linarith)]
    exact test.trans_le (mul_le_mul_of_nonneg_left x (by norm_num))
  have q : 4+(r:ℝ) < Ten.dial n := by linarith [(Ten.dial_estimates hn).1]
  have z : 4+r < Ten.dial n := by exact_mod_cast q
  unfold times Ten.deficit;omega

lemma height_low (hn : 65536 ≤ n) (hu : u^2 ≤ n) : 2*u ≤ liftHeight n := by
  unfold liftHeight
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have a : (u:ℝ)^2 ≤ n := by exact_mod_cast hu
  have b : 8 ≤ log (2*(n:ℝ)) :=
    (show 8 ≤ log (n:ℝ) by linarith [Fast.base_log hn]).trans
      (log_le_log (Fast.npos hn) (by linarith [Fast.npos hn]))
  have lb : 0 ≤ log (2*(n:ℝ)) := by linarith
  apply (le_sqrt (by positivity) (by positivity)).mpr
  nlinarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n)]

lemma run_grant (h : Ready lo (1024*W)) (a : lo ≤ n) (g : ℕ) :
    (W:ℝ)^g * M n ≤ M (n+g) := by
  have p := DP.exact_grant h a g
  rw [Nat.cast_mul,mul_pow] at p
  norm_num only [Nat.cast_ofNat] at p
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1024:ℝ)^g)
  linarith only [p]

def liftBank (m : ℕ) := liftHeight (Ten.principal m)

lemma credit (h : Capacity lo u W g r i) (a : lo ≤ m) :
    (m:ℝ)^10 ≤ 128*factor m ^ times m * (↑(2*liftBank m:ℕ):ℝ) * (W:ℝ)^g := by
  have d := forecast h a
  obtain ⟨hl,_,hu,_,_,test⟩ := h
  have hm := hl.trans a
  have sz : m ≤ Ten.principal m := by unfold Ten.principal;omega
  have ht := height_low (hm.trans sz) (hu.trans (a.trans sz))
  have up : (4:ℝ)*u ≤ (↑(2*liftBank m:ℕ):ℝ) := by
    exact_mod_cast (show 4*u ≤ 2*liftBank m by unfold liftBank;omega)
  have f : 0.0745 * (u:ℝ) ≤ factor m := by
    unfold factor;gcongr;exact le_sqrt_of_sq_le (by exact_mod_cast hu.trans a)
  have q : factor m ^ 20 = (0.0745:ℝ)^20 * (m:ℝ)^10 := by
    unfold factor;rw [mul_pow,show (20:ℕ)=2*10 by decide,pow_mul (√(m:ℝ)),sq_sqrt (by positivity)]
  have fac : 1 ≤ factor m := by linarith [factor_bound hm]
  have v := pow_le_pow_right₀ fac d
  rw [pow_add,q] at v
  calc
    _ ≤ 128*(0.0745:ℝ)^20*(0.0745*u)^r*(4*u)*(W:ℝ)^g * (m:ℝ)^10 :=
      le_mul_of_one_le_left (by positivity) test
    _ = 128*((0.0745:ℝ)^20 * (m:ℝ)^10 * (0.0745*u)^r)*(4*u)*(W:ℝ)^g := by ring
    _ ≤ _ := by
      have vv := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f r)
        (by positivity : 0 ≤ (0.0745:ℝ)^20*(m:ℝ)^10)).trans v
      gcongr

theorem financed (h : Capacity lo u W g r i) (a : lo ≤ n) :
    Budget n (n+g) (2*liftBank (n+g)) := by
  have c := credit h (show lo ≤ n+g by omega)
  apply (mul_le_mul_of_nonneg_right c (M_pos n).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (run_grant h.2.2.2.1 a g)
  unfold factor;positivity

end
end BD.Optim.Lift
