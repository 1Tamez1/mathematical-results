import Proof.Law
import Proof.Failures

/-! Independent flips at an arbitrary real rate at most one half.
Integrate at a surviving coordinate, chosen before seeing its bit.
The resulting estimate avoids any large-deviation theorem. -/
namespace BD.Flip
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

structure Rate where
  a : ℝ
  pos : 0 ≤ a
  half : 2*a ≤ 1

variable {X K : Type} [DecidableEq X] [Fintype X] [Field K]
  (r : Rate) {m l d : ℕ}

def coin : Law Bool where
  mass b := if b then r.a else 1-r.a
  nn b := by cases b <;> simp <;> linarith [r.pos,r.half]
  total := by simp

def masked (x : X → ℤ) (S : Finset X) (w : X → Bool) : X → ℤ :=
  fun i => if i ∈ S then x i else if w i then 1-x i else x i

def trial (x : X → ℤ) := masked x ∅
def draw (A : Matrix X X ℤ) (w : X → X → Bool) :=
  sample (fun i => trial (A i)) w

lemma trial_bit {x : X → ℤ} (b : ∀ i, Bit (x i)) (w : X → Bool) (i : X) :
    Bit (trial x w i) := by
  rcases b i with e | e <;> cases t : w i <;> simp [Bit,trial,masked,e,t]
lemma binary {A : Matrix X X ℤ} (b : Binary A) (w : X → X → Bool) : Binary (draw A w) :=
  fun i => trial_bit (b i) (w i)

lemma coin_E (g : Bool → ℝ) :
    (coin r).E g = (1-2*r.a)*g false + r.a*(g false + g true) := by
  rw [Law.E,Fintype.sum_bool]
  simp only [coin,↓reduceIte,Bool.false_eq_true]
  ring

lemma switch (x : X → ℤ) (S : Finset X) (w : X → Bool) {i : X} (hi : i ∉ S) :
    masked x S (Function.update w i false) = masked x (insert i S) w ∧
    masked x S (Function.update w i true) =
      masked x (insert i S) w + Pi.single i (1-2*x i) := by
  constructor <;> ext j <;> by_cases q : j = i
  all_goals try subst j
  all_goals simp [masked, *] <;> ring

lemma costs_one (V : Submodule K (X → K)) {i : X} (hi : axis K i ∉ V)
    (z : X → K) {u : ℤ} (hu : Bit u) :
    flag (z ∈ V) + flag (z + ((↑(1-2*u:ℤ):K) • axis K i) ∈ V) ≤
      flag (z ∈ grow V (axis K i)) := by
  let v := ((↑(1-2*u:ℤ):K) • axis K i)
  have no : v ∉ V := by
    rcases hu with e | e <;> simp [v,e,hi]
  have yes : v ∈ grow V (axis K i) := (grow _ _).smul_mem _ (mem_grow _ _)
  by_cases h : z ∈ V
  · have hn : z + v ∉ V := fun t => no ((V.add_mem_iff_right h).mp t)
    rw [flag_not _ hn,add_zero]
    exact flag_mono fun t => le_grow V (axis K i) t
  rw [flag_not _ h,zero_add]
  exact flag_mono fun t => ((grow V (axis K i)).add_mem_iff_left yes).mp (le_grow V (axis K i) t)

def allowance (l d : ℕ) : ℝ := (1/2:ℝ)^l + (1-r.a)^d * (1-(1/2:ℝ)^l)
lemma allowance_nn (l d : ℕ) : 0 ≤ allowance r l d := by
  have a : 0 ≤ 1-r.a := by linarith [r.half]
  exact add_nonneg (by positivity) (mul_nonneg (pow_nonneg a _)
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))))
lemma allowance_step (l d : ℕ) :
    (1-2*r.a) * allowance r (l+1) d + r.a * allowance r l d ≤ allowance r (l+1) (d+1) := by
  have a : 0 ≤ 1-r.a := by linarith [r.half]
  unfold allowance
  rw [pow_succ (1-r.a),pow_succ (1/2:ℝ)]
  nlinarith only [mul_nonneg (mul_nonneg r.pos (pow_nonneg a d)) (show 0 ≤ (1/2:ℝ)^l by positivity)]

lemma conditional_bound (H : ℕ → ℕ → ℝ)
    (start : ∀ l, H l 0 = 1) (stop : ∀ d, H 0 d = 1)
    (step : ∀ l d, (1-2*r.a)*H (l+1) d + r.a*H l d ≤ H (l+1) (d+1))
    (x : X → ℤ) (b : ∀ i, Bit (x i))
    (V : Submodule K (X → K)) (y : X → K) (S : Finset X)
    (hs : S.card+d ≤ m) (hv : Spread V m l) :
    ((coin r).iid X).prob (fun w => vec K (masked x S w) + y ∈ V) ≤ H l d := by
  induction d generalizing S l V with
  | zero =>
    rw [start]
    exact Law.prob_le _ _
  | succ d ih =>
    cases l with
    | zero =>
      rw [stop]
      exact Law.prob_le _ _
    | succ l =>
      have non : ¬ outside V ⊆ S := fun u => by
        have := (hv.now).trans (card_le_card u)
        omega
      obtain ⟨i,hi,free⟩ := not_subset.mp non
      have count : (insert i S).card+d ≤ m := by rw [card_insert_of_notMem free]; omega
      let g (w : X → Bool) := vec K (masked x (insert i S) w) + y
      let W := grow V (axis K i)
      have main := ih V (insert i S) count hv
      have alt := ih W (insert i S) count (hv.grow _)
      apply le_trans _ (step l d)
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left main
        (sub_nonneg.mpr r.half)) (mul_le_mul_of_nonneg_left alt r.pos))
      unfold Law.prob
      rw [(coin r).resample i,←Law.factor,←Law.factor,←Law.add]
      apply Law.mono
      intro w
      simp only [coin_E,(switch x S w free).1,(switch x S w free).2,vec_add,vec_single]
      rw [add_right_comm (vec K (masked x (insert i S) w)) _ y]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (costs_one V (mem_outside.mp hi)
        (g w) (b i)) r.pos)

lemma conditional (x : X → ℤ) (b : ∀ i, Bit (x i))
    (V : Submodule K (X → K)) (y : X → K) (S : Finset X)
    (hs : S.card+d ≤ m) (hv : Spread V m l) :
    ((coin r).iid X).prob (fun w => vec K (masked x S w) + y ∈ V) ≤ allowance r l d :=
  conditional_bound r (allowance r) (by intro; simp [allowance])
    (by intro; simp [allowance]) (allowance_step r) x b V y S hs hv

theorem affine (x : X → ℤ) (b : ∀ i, Bit (x i))
    (V : Submodule K (X → K)) (y : X → K) (hv : Spread V m l) :
    ((coin r).iid X).prob (fun w => vec K (trial x w) + y ∈ V) ≤ allowance r l m :=
  conditional r x b V y ∅ (by simp) hv

end
end BD.Flip
