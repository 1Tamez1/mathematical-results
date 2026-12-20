import Channel.PlainCorrect
import Channel.LiveCorrect

/-! The menu consists of a projection and a polynomial code for each
usable stage. An offer fixes the exact alphabet and the number of seeds.
The decoder of a selected offer has no seed argument. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

inductive Design where
  | projection (u : ℕ)
  | polynomial (j P B : ℕ)
deriving Repr, DecidableEq

def messages (n k m : ℕ) : Design → ℕ
  | .projection u => plainSize n k m u
  | .polynomial j _ B => Evaluation.count n B (k-j+1) k m

def seeds : Design → ℕ
  | .projection _ => 1
  | .polynomial _ P _ => P

def program (n k m : ℕ) (d : ℚ) :
    (v : Design) → Machine (k+m) k (messages n k m v) (seeds v) ℚ
  | .projection u => plain n k m u d
  | .polynomial j P B => live n B (k-j+1) k m j P d

noncomputable section

def analog (n k m : ℕ) (δ : ℝ) :
    (v : Design) → Machine (k+m) k (messages n k m v) (seeds v) ℝ
  | .projection u => plainReal n k m u δ
  | .polynomial j P B => liveReal n B (k-j+1) k m j P δ

end

theorem program_refines (n k m : ℕ) (d : ℚ) (v : Design) :
    Refines (program n k m d v) (analog n k m d v) := by
  cases v with
  | projection u => exact plain_refines _ _ _ _ _
  | polynomial j P B => exact live_refines _ _ _ _ _ _ _ _

def better (n k m : ℕ) (x y : Design) :=
  if messages n k m x ≤ messages n k m y then x else y

lemma better_first (n k m : ℕ) (x y : Design) :
    messages n k m (better n k m x y) ≤ messages n k m x := by
  rw [better]
  split <;> omega

lemma better_second (n k m : ℕ) (x y : Design) :
    messages n k m (better n k m x y) ≤ messages n k m y := by
  rw [better]
  split <;> omega

def select (n k m u : ℕ) (bid : ℕ → Design) : ℕ → Design
  | 0 => .projection u
  | i+1 => better n k m (select n k m u bid i) (bid (i+1))

lemma select_initial (n k m u : ℕ) (bid : ℕ → Design) (i : ℕ) :
    messages n k m (select n k m u bid i) ≤ plainSize n k m u := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (better_first _ _ _ _ _).trans ih

lemma select_bid (n k m u : ℕ) (bid : ℕ → Design) {i : ℕ} (a : 0 < j) (b : j ≤ i) :
    messages n k m (select n k m u bid i) ≤ messages n k m (bid j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_lt_of_le b with rfl|e
    · exact better_second _ _ _ _ _
    exact (better_first _ _ _ _ _).trans (ih (Nat.le_of_lt_succ e))

lemma select_cases (n k m u : ℕ) (bid : ℕ → Design) (i : ℕ) :
    select n k m u bid i = .projection u ∨
      ∃ j, 0 < j ∧ j ≤ i ∧ select n k m u bid i = bid j := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [select,better]
    split
    · rcases ih with g|⟨j,a,b,c⟩
      · exact Or.inl g
      exact Or.inr ⟨j,a,by omega,c⟩
    exact Or.inr ⟨i+1,by omega,le_rfl,rfl⟩

end Channel.Arithmetic
