import Constants.Center
import Constants.Amplified

/-! Rounding binary linear forms while automatically preserving integer inputs. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {m H R : ℕ}

def Tight (m H : ℕ) :=
  ∃ R B, 0 < m ∧ Density m R B ∧ (m:ℝ)*log (2*(m:ℝ)*B) < 2*(2*(H:ℝ)+1)^2

lemma live {α : X → ℝ} {w : X → Bool} (h : (law α).mass w ≠ 0)
    (i : X) (d : ℤ) (e : α i = d) : choose (α i) (w i) = d := by
  have n : (lottery (α i)).mass (w i) ≠ 0 := by
    intro z;apply h
    exact prod_eq_zero (mem_univ i) z
  rw [e] at n ⊢
  cases v : w i with
  | false => simp [choose]
  | true => rw [v] at n;simp [lottery] at n

lemma choose_live {Ω : Type} [Fintype Ω] (μ : Law Ω) (P Q : Ω → Prop)
    (h : μ.prob Q < μ.prob P) :
    ∃ w, μ.mass w ≠ 0 ∧ P w ∧ ¬ Q w := by
  by_contra! contra
  apply h.not_ge
  apply sum_le_sum
  intro w _
  by_cases z : μ.mass w = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (flag_mono (contra w z)) (μ.nn w)

lemma centered_all (α : X → ℝ) (x : J → X → ℝ)
    (sz : Fintype.card X ≤ m) (num : Fintype.card J ≤ m) (p : Tight m H)
    (sq : ∀ j, ∑ i, x j i ^ 2 ≤ (m:ℝ)) :
    ∃ w, (law α).mass w ≠ 0 ∧ center α w ∧ ∀ j, |error α (x j) w| < 2*(H:ℝ)+1 := by
  obtain ⟨R,B,pm,d,c⟩ := p
  let L := 2*(H:ℝ)+1
  let v : ℝ := 2*exp (-(2*L^2/(m:ℝ)))
  let P (j : J) (w) := L ≤ |error α (x j) w|
  have t := (law α).index (g:=P) (a:=v)
    (fun j => two_tails (by positivity) (by unfold L;positivity) α _ (sq j))
  have bp := d.2.1
  have small : (B:ℝ)*((m:ℝ)*v) < 1 := by
    unfold v
    rw [show (B:ℝ)*((m:ℝ)*(2*exp (-(2*L^2/(m:ℝ))))) =
      (2*(m:ℝ)*B)*exp (-(2*L^2/(m:ℝ))) by ring,←log_lt_log_iff (by positivity) (by norm_num),
      log_one,log_mul (by positivity) (exp_pos _).ne',log_exp]
    have r : log (2*(m:ℝ)*B) < 2*L^2/m := (lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mpr c
    linarith
  have h : (law α).prob (fun w => ∃ j, P j w) < (law α).prob (center α) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg B)
    apply lt_of_lt_of_le _ (central sz d α)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (t.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) (by unfold v;positivity))) (Nat.cast_nonneg B)) small
  obtain ⟨w,hw,g,u⟩ := choose_live _ _ _ h
  exact ⟨w,hw,g,fun j => not_le.mp fun z => u ⟨j,z⟩⟩

theorem tight_round (α : X → ℝ) (x : J → X → ℤ)
    (bits : ∀ j i, (∃ d : ℤ, α i = d) ∨ Bit (x j i))
    (sz : Fintype.card X ≤ m) (num : Fintype.card J ≤ m) (p : Tight m H) :
    ∃ c : X → ℤ, (∀ i d, α i = (d:ℤ) → c i = d) ∧
      ∀ j, |∑ i, ((c i:ℝ)-α i)*(x j i:ℝ)| < (H:ℝ)+1 := by
  let y (j : J) (i : X) := if Bit (x j i) then 2*(x j i:ℝ)-1 else 0
  have sq (j) : ∑ i, y j i ^ 2 ≤ (m:ℝ) := by
    have e (i) : y j i ^ 2 ≤ 1 := by
      unfold y;split
      · next b => rcases b with h|h <;> norm_num [h]
      norm_num
    apply (sum_le_sum (s:=univ) (fun i _ => e i)).trans
    simpa using sz
  obtain ⟨w,hw,g,u⟩ := centered_all α y sz num p sq
  refine ⟨fun i => choose (α i) (w i),live hw,fun j => ?_⟩
  have h : error α (y j) w = 2*(∑ i, err (α i) (w i)*(x j i:ℝ))-deviation α w := by
    rw [error,deviation,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases bits j i with ⟨d,e⟩|b
    · unfold err;rw [live hw i d e,e];ring
    rw [show y j i=2*(x j i:ℝ)-1 from if_pos b];ring
  have q := u j;rw [h] at q
  change |∑ i, err (α i) (w i)*(x j i:ℝ)| < _
  rw [abs_lt];constructor <;> linarith [(abs_le.mp g).1,(abs_le.mp g).2,(abs_lt.mp q).1,(abs_lt.mp q).2]

end
end BD.Optim.Discrepancy
