import Constants.NineCaps
import Constants.TightBand

/-! Locally constant upper bounds on the last three banks. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
open Flex Discrepancy
variable {lo hi i j r W u g U V L R K S δ : ℕ}

lemma deficit_small (hn : 65536 ≤ n) (h : n ≤ hi) (l : 6 ≤ d)
    (test : (4.58:ℝ)^2*high8 hi i ≤ (d:ℝ)^2) :
    Ten.deficit n ≤ d+18 := by
  have b := (log_le_log (Fast.npos hn)
    (show (n:ℝ) ≤ hi by exact_mod_cast h)).trans (high8_ok i (show 0<hi by omega))
  have g : 4.58*√(log (n:ℝ)) ≤ d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by linarith [base_log hn])]
    exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4.58^2)).trans test
  have t := Nat.ceil_le.mpr g
  unfold Ten.deficit Ten.dial;omega

lemma short_height (hm : 0 < m) (h : m ≤ hi)
    (test : (hi:ℝ)*high8 (2*hi) i ≤ 2*(U:ℝ)^2) : liftHeight m ≤ U := by
  have up : (m:ℝ) ≤ hi := by exact_mod_cast h
  have lm := log_nonneg (by exact_mod_cast (show 1 ≤ 2*m by omega) : 1 ≤ 2*(m:ℝ))
  have l := (log_le_log (by positivity : 0 < 2*(m:ℝ))
    (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 2))).trans
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using high8_ok i (show 0<2*hi by omega))
  have q := (mul_le_mul up l lm (by positivity)).trans test
  have t : √((m:ℝ)*log (2*(m:ℝ))/2) ≤ (U:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  exact Nat.floor_le_of_le t

theorem upper_band (ready : Capacity lo u W g r i)
    (a : lo ≤ n) (h : n ≤ hi) (l : 6 ≤ d)
    (test : (4.58:ℝ)^2*high8 (hi+g) j ≤ (d:ℝ)^2)
    (top : (↑(hi+(g+d+35):ℕ):ℝ)*high8 (2*(hi+(g+d+35))) k ≤ 2*(↑(S*U:ℕ):ℝ)^2)
    (h1 : Tight (hi+(g+d+35)) U) (bank : 1 ≤ U) (cb : Codec U L)
    (h2 : Close (hi+(g+d+35)+1+L) K S V δ) (rb : Codec V R) :
    Covers n (n + (g+d+35+1+L+δ+2*R)) := by
  have hl := ready.1.trans a
  have hm : 65536 ≤ n+g := by omega
  have df := deficit_small hm (by omega : n+g ≤ hi+g) l test
  have small : Ten.principal (n+g) ≤ n+(g+d+35) := by unfold Ten.principal;omega
  have ch : liftBank (n+g) ≤ S*U := short_height (by unfold Ten.principal;omega) (by omega) top
  obtain ⟨Y,fy,dy,B,hb,sz,det⟩ := lifted hm (financed ready a)
  have pay : (M n:ℤ) ≤ (S:ℤ)*(2*U)*|B.det| := by
    apply det.trans;apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast (show 2*liftBank (n+g) ≤ S*(2*U) by rw [←mul_left_comm];gcongr)
  exact clear_tight (by omega) h hb.binary hb.nz hb.defic (sz.trans small) pay
    h1 bank cb h2 rb

end
end BD.Optim.Lift
