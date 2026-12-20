import Presentation.BoxBall

/-! A product majorant for the probability of hitting an input box.
One can choose different sample vertices on different fixed axes. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {x : Fin (n+1)} {v : Point n r} {s : List (Point n r)}

def ticket (d : ℕ) : {r : ℕ} → Point n r → List (Point n r) → ℝ
  | 0, _, _ => 1
  | _+1, (a,b), s => ticket d a (s.map Prod.fst) * tally d b (s.map Prod.snd)

lemma ticket_nonneg (d : ℕ) (v : Point n r) (s : List (Point n r)) :
    0 ≤ ticket d v s := by
  induction r with
  | zero => exact zero_le_one
  | succ r ih =>
    rcases v with ⟨x,y⟩
    rw [ticket]
    exact mul_nonneg (ih _ _) ((width_pos _ _).le.trans (tally_low _ _ _))

lemma lower_ticket {z : Box n r} (h : Inherited s z) (c : Close d v (left z)) :
    (width n d)^(grid n r).dim z ≤ ticket d v s := by
  induction r with
  | zero => simp [grid,point,ticket]
  | succ r ih =>
    rcases v with ⟨x,y⟩
    rcases z with ⟨a,b⟩
    rw [Inherited] at h
    change Close d x (left a) ∧ Gap d y (atLeft b) at c
    rw [ticket]
    change width n d ^ ((grid n r).dim a + (line n).dim b) ≤ _
    rw [pow_add]
    refine mul_le_mul (ih h.1 c.1) ?_ (pow_nonneg (width_pos _ _).le _) (ticket_nonneg _ _ _)
    rcases b with b|b
    · change width n d ^ 0 ≤ _
      rw [pow_zero]
      exact tally_hit (h.2 b rfl) c.2
    change width n d ^ 1 ≤ _
    rw [pow_one]
    exact tally_low _ _ _

lemma expectation_nonneg [Fintype X] (t : ℕ) {f : List X → ℝ} (a : ∀ s, 0 ≤ f s) :
    0 ≤ avg t f := by
  rw [← mass_zero (X:=X) t]
  apply mass_le_avg a
  exact fun _ h => (h rfl).elim

lemma ticket_avg (t d : ℕ) (v : Point n r) :
    avg t (ticket d v) ≤ ((t+1:ℝ) * width n d)^r := by
  induction r with
  | zero =>
    change avg t (fun _s : List (Point n 0) => (1:ℝ)) ≤ _
    rw [avg_const,pow_zero]
  | succ r ih =>
    rcases v with ⟨x,y⟩
    have e : avg t (ticket (n:=n) (r:=r+1) d (x,y)) =
        avg t (ticket d x) * avg t (tally d y) := avg_product t _ _
    rw [e,pow_succ]
    have := width_pos n d
    refine mul_le_mul (ih x) (avg_tally _ _ _) ?_ (by positivity)
    exact expectation_nonneg t (fun s => this.le.trans (tally_low _ _ _))

def payment (d i : ℕ) (v : Point n r) (s : List (Point n r)) :=
  ((width n d)^i)⁻¹ * ticket d v s

lemma payment_nonneg (d i : ℕ) (v : Point n r) (s : List (Point n r)) :
    0 ≤ payment d i v s :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (width_pos _ _).le _)) (ticket_nonneg _ _ _)

lemma pays {z : Box n r} (h : Inherited s z) (c : Close d v (left z))
    (e : (grid n r).dim z = i) : 1 ≤ payment d i v s := by
  subst i
  rw [payment,← div_eq_inv_mul,le_div_iff₀ (pow_pos (width_pos _ _) _),one_mul]
  exact lower_ticket h c

lemma payment_avg (d : ℕ) (p : i ≤ r) (v : Point n r) :
    avg (i+1) (payment d i v) ≤ (i+2:ℝ)^r * width n d ^ (r-i) := by
  unfold payment
  rw [avg_scale]
  have e := width_pos n d
  refine (mul_le_mul_of_nonneg_left (ticket_avg (i+1) d v) (by positivity)).trans_eq ?_
  rw [← div_eq_inv_mul,div_eq_iff (pow_pos e _).ne',mul_pow,mul_assoc,← pow_add,
    Nat.sub_add_cancel p,Nat.cast_succ]
  ring

end
end Presentation.Mesh
