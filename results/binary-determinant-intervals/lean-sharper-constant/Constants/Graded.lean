import Constants.Falling

/-! Finance level-dependent rates using the local rank gauge. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {a b k c q z : ℝ}

structure Graded (t : ℕ) (b c k : ℝ) : Prop extends Setup t b c k where
  startOne : 1 ≤ c

def floorWidth (t : ℕ) : ℝ := ↑(t+1:ℕ)
lemma floor_pos (t : ℕ) : 0 < floorWidth t := by unfold floorWidth;positivity
lemma width_start (i : Fin n) : floorWidth t ≤ width t i :=
  Nat.cast_le.mpr (le_max_left _ _)

lemma Graded.lower (h : Graded t b c k) (i : Fin n) :
    0 ≤ falling c (floorWidth t) (width t i) :=
  div_nonneg (h.cost.trans (amount_ge (floor_pos _) (width_start _)))
    (Nat.cast_nonneg _)

lemma Graded.upper (h : Graded t b c k) (i : Fin n) :
    falling c (floorWidth t) (width t i) ≤ b := by
  apply (decreases h.startOne (floor_pos t) le_rfl (width_start i)).trans
  rw [falling,amount,add_sub_cancel_right]
  exact (div_le_iff₀ (floor_pos _)).mpr h.fit

def Graded.level (h : Graded t b c k) (i : Fin n) : Rate where
  a := falling c (floorWidth t) (width t i)
  pos := h.lower i
  half := by linarith [h.upper i,h.cap]

lemma Graded.positive (h : Graded t b c k) (i : Fin n) : 0 < 1-2*(h.level i).a := by
  unfold level;dsimp;linarith [h.upper i,h.cap]

lemma Graded.protect (h : Graded t b c k) (i : Fin n) :
    (1-(h.level i).a)^width t i ≤
      (1-2*(h.level i).a)*(exp (k*b-c) * (floorWidth t / width t i)) := by
  let w : ℝ := width t i
  let r := floorWidth t
  let a := (h.level i).a
  have p := floor_pos t
  have le : r ≤ w := width_start i
  have wp := lt_of_lt_of_le p le
  have at0 : c ≤ amount c r w := amount_ge p le
  have e : w*a = amount c r w := mul_div_cancel₀ _ wp.ne'
  have corr : 2-amount c r w/2+(2-amount c r w/3)*a+factor3 b*a^2 ≤ k := by
    have d : 2-c/2+(2-c/3)*a+factor3 b*a^2 ≤ k := h.corr (h.lower i) (h.upper i)
    linarith only [d,at0,mul_le_mul_of_nonneg_right at0 (show 0 ≤ a from h.lower i)]
  have eq : exp (k*b-amount c r w) = exp (k*b-c)*(r/w) := by
    rw [show k*b-amount c r w = k*b-c+log (r/w) by
      rw [log_div p.ne' wp.ne',amount];ring,exp_add,exp_log (div_pos p wp)]
  exact (pivot_drift (h.lower i) (h.upper i) h.cap (w:=width t i) e corr h.nonneg).trans_eq
    (congrArg (fun x => (1-2*a)*x) eq)

lemma Graded.tally (h : Graded t b c k) (hn : t+1 ≤ n) (K : ℕ) {U : ℝ → ℝ}
    (hu : ∀ x : ℝ, 0 < x → HasDerivAt U (falling c (floorWidth t) x ^ K) x) :
    ∑ i : Fin n, (h.level i).a^K ≤
      floorWidth t*(c/floorWidth t)^K+U n-U (floorWidth t) := by
  apply le_trans _ (falling_sum hn h.startOne hu)
  unfold level width;dsimp
  rw [Fin.sum_univ_eq_sum_range
    (fun j => falling c (floorWidth t) ↑(max (t+1) (n-j)) ^ K),←sum_range_reflect]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [show n - (n-1-i) = i+1 by have := mem_range.mp hi;omega]
  rfl

end
end BD.Optim.Flex
