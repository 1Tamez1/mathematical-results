import Constants.RoundMany

/-! A central probability certificate for the sum of independent rounding
errors, from a finite summation-by-parts identity. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {m H R : ℕ}

def variance (a : ℝ) := Int.fract a * (1-Int.fract a)
def var (α : X → ℝ) := ∑ i, variance (α i)
def deviation (α : X → ℝ) (w : X → Bool) := ∑ i, err (α i) (w i)

lemma variance_nonneg (a : ℝ) : 0 ≤ variance a :=
  mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma variance_upper (a : ℝ) : variance a ≤ 1/4 := by
  unfold variance;nlinarith [sq_nonneg (Int.fract a - 1/2)]

lemma var_upper (α : X → ℝ) (h : Fintype.card X ≤ m) : var α ≤ (m:ℝ)/4 := by
  apply (sum_le_sum (s:=univ) (fun i _ => variance_upper (α i))).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith [(Nat.cast_le (α:=ℝ)).mpr h]

lemma err_false (x : ℝ) : err x false = -Int.fract x := by
  simp only [err,choose,Int.fract,Bool.false_eq_true,if_false];ring

lemma err_true (x : ℝ) : err x true = 1-Int.fract x := by
  simp only [err,choose,Int.fract,Int.cast_add,Int.cast_one,if_true];ring

lemma jump (a : ℝ) (f : Bool → ℝ) :
    (lottery a).E (fun b => err a b * f b) = variance a * (f true - f false) := by
  simp only [Law.E,lottery,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,
    err_false,err_true,variance]
  ring

lemma swap_effect (α : X → ℝ) (w : X → Bool) (i : X) :
    deviation α (Function.update w i true) = deviation α (Function.update w i false) + 1 := by
  unfold deviation
  rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ (fun j => err (α j)
    (Function.update w i false j)) (mem_univ i),Function.update_self,Function.update_self,
    err_true,err_false]
  have e : (∑ j ∈ univ.erase i, err (α j) (Function.update w i true j)) =
      ∑ j ∈ univ.erase i, err (α j) (Function.update w i false j) := by
    exact sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1,Function.update_of_ne (mem_erase.mp hj).1]
  rw [e];ring

lemma summation (α : X → ℝ) (f : ℝ → ℝ) :
    (law α).E (fun w => deviation α w * f (deviation α w)) =
      ∑ i, variance (α i) * (law α).E (fun w =>
        f (deviation α (Function.update w i true)) - f (deviation α (Function.update w i false))) := by
  let G (i : X) (w : X → Bool) := err (α i) (w i) * f (deviation α w)
  have e (w) : deviation α w * f (deviation α w) = ∑ i, G i w := by
    unfold G;rw [←sum_mul];rfl
  simp_rw [e]
  rw [Flip.E_sum _ G]
  apply sum_congr rfl
  intro i _
  rw [law,Flex.resample _ i,←Law.factor]
  unfold G
  simp only [Function.update_self]
  exact congrArg (Law.E _) (funext fun w => jump _ (fun b => f (deviation α (Function.update w i b))))

lemma summation_le (α : X → ℝ) (f g : ℝ → ℝ)
    (jump : ∀ t, f (t+1) - f t ≤ g t ∧ f (t+1)-f t ≤ g (t+1)) :
    (law α).E (fun w => deviation α w * f (deviation α w)) ≤
      var α * (law α).E (fun w => g (deviation α w)) := by
  rw [summation,var,sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (variance_nonneg _)
  apply Law.mono
  intro w
  rw [swap_effect]
  have h := jump (deviation α (Function.update w i false))
  cases e : w i with
  | false =>
    have : Function.update w i false = w := by rw [←e,Function.update_eq_self]
    rw [this] at h ⊢;exact h.1
  | true =>
    have : Function.update w i true = w := by rw [←e,Function.update_eq_self]
    rw [←swap_effect,this] at h ⊢
    exact h.2

end
end BD.Optim.Discrepancy
