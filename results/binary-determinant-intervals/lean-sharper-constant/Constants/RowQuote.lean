import Constants.RowRun

/-! Scale the aggregate prices into the integer units used by the
grouped exposure proof. The entire unevaluated tail is charged at the
worst price, regardless of the initial deficiency. -/
namespace BD.Optim.Coupled
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex Amplify
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w N C a k d t j : ℕ} {u v : ℕ → ℝ} {F G : Table}
    {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
    {Z R S U V : ℝ}
open Flex.DP
variable {b : ℕ} {l : List Rule} {orders : List ℕ}

def stretch (N C : ℕ) := (N+C+1)*scoreBase
def unit (N C : ℕ) : ℝ := stretch N C / (cash:ℝ)
lemma stretch_pos (N C : ℕ) : 0 < stretch N C := by unfold stretch scoreBase;positivity
lemma unit_pos (N C : ℕ) : 0 < unit N C := div_pos (by exact_mod_cast stretch_pos N C) cash_pos

lemma terminal_cap (p : Path C l) (d j : ℕ) : terminal l j d ≤ (scoreBase:ℝ) := by
  exact Nat.cast_le.mpr ((back_valid (by decide : 1 ≤ 1) (fun i hi => (p i hi).1) j).full d)

lemma cover_cap (p : Path C l) (orders : List ℕ) (d j : ℕ) :
    priceFor (terminal l) orders j d ≤ (scoreBase:ℝ) := by
  induction orders generalizing d with
  | nil => exact terminal_cap p d j
  | cons a t ih =>
    simp only [priceFor,earlier,rewind]
    have f (i v : ℕ) : blend (secondRisk (percent a) v)
        (priceFor (terminal l) t j i) (priceFor (terminal l) t j (i+1)) ≤ (scoreBase:ℝ) :=
      (blend_le (second_le _ _) (((terminal_fair p).priceFor t).mono j (Nat.le_succ i))).trans
        (ih _)
    let e := max 1 d
    have u : e-1+1 = e := Nat.sub_add_cancel (le_max_left 1 d)
    have z := f (e-1) e
    rw [u] at z
    apply (blend_inc (first_nn e) (first_le e) z (f e e)).trans
    unfold blend;exact le_of_eq (by ring)

lemma full_cap (p : Path C l) (orders : List ℕ) (d : ℕ) (room : reserve N C 1 l < scoreBase) :
    fullPrice N C l orders d ≤ stretch N C := by
  let S := (range C).filter (fun j => eligible j)
  have f : ∑ j ∈ S, priceFor (terminal l) orders j d ≤ (C:ℝ)*scoreBase := by
    apply (sum_le_sum (s:=S) (fun j _ => cover_cap p orders d j)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ C by
      exact (card_filter_le _ _).trans (card_range _).le)) (Nat.cast_nonneg _)
  have z : ((N/2:ℕ):ℝ)*priceFor (terminal l) orders C d ≤ (N:ℝ)*scoreBase := by
    apply (mul_le_mul_of_nonneg_left (cover_cap p orders d C) (Nat.cast_nonneg (α:=ℝ) (N/2))).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N/2≤N by omega)) (Nat.cast_nonneg _)
  have r : (reserve N C 1 l:ℝ) ≤ scoreBase := by exact_mod_cast room.le
  unfold fullPrice totalPrice stretch
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  unfold S at f;linarith only [r,z,f]

def quote (N C : ℕ) (l : List Rule) (orders : List ℕ) (t : ℕ) :=
  written (t-1) (fun i =>
    cup (atIndex (costList N C l orders t) (i+1)*cash) (stretch N C))

lemma term_index (v : List ℕ) {i : ℕ} (u : i<v.length) :
    term cash v i = atIndex v i := by
  simp [term,List.headD_eq_head?_getD,atIndex,List.getElem?_eq_getElem u]

lemma term_past (v : List ℕ) {i : ℕ} (u : v.length ≤ i) :
    term cash v i = cash := by simp [term,List.drop_eq_nil_of_le u]


lemma convert (N C b : ℕ) :
    (b:ℝ) ≤ unit N C * (cup (b*cash) (stretch N C):ℝ) := by
  have g := cup_bound (b*cash) (stretch_pos N C)
  rw [Nat.cast_mul] at g
  rw [unit,div_mul_eq_mul_div,le_div_iff₀ cash_pos];exact g

theorem quote_ok (p : Path C l) (orders : List ℕ) (ht : 1 ≤ t)
    (room : reserve N C 1 l < scoreBase) :
    Bound N C (reserve N C 1 l) (unit N C) (DP.tally (quote N C l orders t))
      (priceFor (terminal l) orders) := by
  intro i
  have sz : (quote N C l orders t).length=t := by simp [quote,written];omega
  let d := max 1 i
  have pd : 1 ≤ d := le_max_left _ _
  have f : fullPrice N C l orders i = fullPrice N C l orders d := by
    cases i with
    | zero =>
      have e (k) := ((terminal_fair p).priceFor orders).start k
      simp only [fullPrice,e];rfl
    | succ i =>
      have e : d=i+1 := max_eq_right (by omega)
      rw [e]
  change fullPrice N C l orders i ≤ unit N C*(term cash (quote N C l orders t) (i-1):ℝ)
  rw [f,show i-1=d-1 by unfold d;omega]
  by_cases le : d≤t
  · rw [term_index _ (by omega),quote,at_written _ (by omega),Nat.sub_add_cancel pd]
    exact (cost_bound N C l orders ht le).trans (convert _ _ _)
  rw [term_past _ (by omega),unit,div_mul_cancel₀ _ cash_pos.ne']
  exact full_cap p orders d room

def combined (N C : ℕ) (l : List Rule) (orders : List ℕ) (t j code : ℕ) :=
  let v := quote N C l orders t
  if level v then DP.execute code j 0 v saving else (0,cash,0)

theorem combined_ok {m y r code : ℕ} (p : Path C l) (ht : 1 ≤ t)
    (fee : reserve N C 1 l < scoreBase)
    (z : combined N C l orders t j code = (m,y,r)) (pr : 0 < r)
    [NeZero n] (nn : n≤N) (size : n≤m) (room : unit N C*y < scoreBase) :
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧
      potential N C B (priceFor (terminal l) orders) < (scoreBase:ℝ)-reserve N C 1 l ∧
      (r:ℝ)*((M n:ℝ)*(scoreBase-unit N C*y)) ≤
        saving*(vol B*(scoreBase-reserve N C 1 l-potential N C B (priceFor (terminal l) orders))) := by
  rw [combined] at z
  split at z
  next ok =>
    have init := begin_at (accepted ok) ((terminal_fair p).priceFor orders)
      (quote_ok p orders ht fee) (Nat.cast_nonneg (α:=ℝ) saving) (unit_pos N C).le
    obtain ⟨v,h,hv⟩ := run_ok _ init z pr
    have e : DP.tally v 0 = y := congrArg (Nat.cast (R:=ℝ)) hv
    rw [←e] at room ⊢
    exact h.start nn size room
  next =>
    simp only [Prod.mk.injEq] at z;omega


end
end BD.Optim.Coupled
