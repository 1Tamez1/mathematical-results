import Presentation.SlotCredit

/-! Collect all constants of the comparison into a single explicit
function of source and target dimensions. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

def perStage (k m j : ℕ) :=
  slackFactor k m j * (credit k m + 1) + 2 * (k+m).choose j

def comparison (k m : ℕ) := 1 + 2 * (90:ℝ)^k * 9^m + 10^k * credit k m +
  ∑ j ∈ range (k+1), perStage k m j

structure Fixed (k m : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  large : 2 * (90:ℝ)^k * 9^m ≤ D
  flat : 10^k * credit k m ≤ D
  stagger : ∀ j, j ≤ k → slackFactor k m j * (credit k m + 1) ≤ D
  seeds : ∀ j, j ≤ k → 2 * ((k+m).choose j:ℝ) ≤ D

lemma slack_nonneg (k m j : ℕ) : 0 ≤ slackFactor k m j := by
  unfold slackFactor overhead rounding hurdle extras expense
  positivity

lemma fixed_comparison (k m : ℕ) : Fixed k m (comparison k m) := by
  have t := credit_pos k m
  have h (j : ℕ) : 0 ≤ perStage k m j := by
    have := slack_nonneg k m j
    unfold perStage
    positivity
  have u := sum_nonneg (s:=range (k+1)) (fun j _ => h j)
  have f : 0 ≤ 2 * (90:ℝ)^k * 9^m := by positivity
  have b : 0 ≤ 10^k * credit k m := by positivity
  have g (j) (v : j ≤ k) : perStage k m j ≤ comparison k m := by
    have e := single_le_sum (f:=perStage k m) (fun i _ => h i)
      (mem_range.mpr (Nat.lt_succ_of_le v))
    unfold comparison
    linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold comparison; linarith
  · unfold comparison; linarith
  · unfold comparison; linarith
  · exact fun j p => le_trans (le_add_of_nonneg_right (by positivity)) (g j p)
  intro j p
  have := slack_nonneg k m j
  exact le_trans (le_add_of_nonneg_left (by positivity)) (g j p)

def Transfer (k m M : ℕ) (L ε δ p D : ℝ) :=
  ∃ (M' P : ℕ) (F : Fin P → RealCode (k+m) k M' L),
    0 < P ∧ p*P ≤ D ∧ (M':ℝ) ≤ D*M ∧ Public ε δ p F

lemma Fixed.projected (b : Fixed k m D) (u : 0 < n) (y : 1 ≤ n*ε)
    (d : 0 < δ) (c : 1 ≤ L) (a : 0 ≤ p) (e : p ≤ 1) (g : flatCount n k m δ ≤ D*M) :
    Transfer k m M L ε δ p D :=
  ⟨_,1,_,by decide,by simpa using e.trans b.one,g,(flat_success k m d y u c).shared a _⟩

end
end Presentation.Mesh
