import Channel.Design
import Channel.RadixLimit

/-! Compare integer alphabet sizes. A stage is discarded exactly when
risk is zero or its base would vanish. The computation makes no real-root
comparison. Ties keep the earlier offer. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

def seedSize (r j : ℕ) (a : ℚ) : ℕ := ⌈(r.choose j:ℚ)/a⌉₊

def first (n : ℕ) (d : ℚ) : ℕ := ⌊4*d*n⌋₊

def bid (n k m : ℕ) (l d a : ℚ) (j : ℕ) : Design :=
  let P := seedSize (k+m) j a
  let B := cap n (k-j+1) k m (banks (k+m) j P) l d
  if 0 < a ∧ 0 < B then .polynomial j P B else .projection (first n d)

def plan (n k m : ℕ) (l d a : ℚ) :=
  select n k m (first n d) (bid n k m l d a) k

noncomputable section

def bidReal (n k m : ℕ) (L δ p : ℝ) (j : ℕ) : Design :=
  let P := seedCount (k+m) j p
  let B := capReal n (k-j+1) k m (banks (k+m) j P) L δ
  if 0 < p ∧ 0 < B then .polynomial j P B else .projection (cycles n δ)

def planReal (n k m : ℕ) (L δ p : ℝ) :=
  select n k m (cycles n δ) (bidReal n k m L δ p) k

lemma first_over (n : ℕ) (d : ℚ) : cycles n d = first n d := by
  rw [cycles,first,← floor_over]
  push_cast
  rfl

lemma seedSize_over (r j : ℕ) (a : ℚ) : seedCount r j a = seedSize r j a := by
  rw [seedCount,seedSize,← ceil_over]
  push_cast
  rfl

lemma bid_over (n k m : ℕ) (l d a : ℚ) : bidReal n k m l d a = bid n k m l d a := by
  funext j
  simp only [bidReal,bid,first_over,seedSize_over,cap_over,Rat.cast_pos]

theorem plan_over (n k m : ℕ) (l d a : ℚ) : planReal n k m l d a = plan n k m l d a := by
  rw [planReal,plan,bid_over,first_over]

lemma plan_flat (n k m : ℕ) (L δ p : ℝ) :
    messages n k m (planReal n k m L δ p) ≤ flatCount n k m δ :=
  select_initial _ _ _ _ _ _

lemma plan_choice (n m : ℕ) (L δ : ℝ) (a : 0 < p) (v : 0 < j) (c : j ≤ k)
    (b : 0 < capReal n (k-j+1) k m (banks (k+m) j (seedCount (k+m) j p)) L δ) :
    messages n k m (planReal n k m L δ p) ≤
      Evaluation.count n (capReal n (k-j+1) k m (banks (k+m) j (seedCount (k+m) j p)) L δ)
        (k-j+1) k m := by
  refine (select_bid n k m (cycles n δ) (bidReal n k m L δ p) v c).trans ?_
  simp only [bidReal,if_pos (And.intro a b),messages,le_refl]

end

end Channel.Arithmetic
