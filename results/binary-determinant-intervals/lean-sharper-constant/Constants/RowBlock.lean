import Constants.PriceSlope

/-! A group of k+1 consecutive updates, certified by integer arithmetic. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace DP
variable {a q w j k d t : ℕ} {v u : List ℕ}
variable {b : ℕ}

def shift (a w k : ℕ) (v : List ℕ) :=
  moved v (ramps a k (initial a (w+1)) v) (k+1)

def scaled (a k b : ℕ) := (base-2*a)^(k+1)*b/base^(k+1)

lemma lower {x y : ℝ} (p : Portfolio t w (tally v) cash saving x)
    (hy : 0 ≤ y) (le : y ≤ x) : Portfolio t w (tally v) cash saving y := by
  refine ⟨p.good,hy,?_⟩
  intro n _ s A ba nz sz room
  obtain ⟨B,hB,d,df,volb⟩ := p.produce s A ba nz sz room
  exact ⟨B,hB,d,df,(mul_le_mul_of_nonneg_right le (positive_score nz room).le).trans volb⟩

lemma through (p : Portfolio t w (tally v) cash saving b)
    (h : 2*a < base) (ok : level (shift a w k v) = true) :
    Portfolio t (w+(k+1)) (tally (shift a w k v)) cash saving (scaled a k b) := by
  let s := ramps a k (initial a (w+1)) v
  have move : tally (shift a w k v) = linear v s (k+1) :=
    tally_moved (ramps_size _ _ _ _) _
  have finish := accepted ok
  rw [move] at finish
  have aux (i : ℕ) (hi : i ≤ k+1) :
      Portfolio t (w+i) (linear v s i) cash saving (b*(1-2*(portion a h).a)^i) := by
    induction i with
    | zero => rw [linear_zero,pow_zero,mul_one,Nat.add_zero];exact p
    | succ i ih =>
      have now := ih (by omega)
      have good := linear_good p.good finish hi
      have rate := price_step h (show i ≤ k by omega) now.good
      exact now.extend good rate (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (portion_pos h).le _)) (by rw [pow_succ,mul_assoc])
  apply lower _ (Nat.cast_nonneg _) (kept h (k+1) b)
  rw [move];exact aux _ le_rfl

def choice (code i : ℕ) := (code >>> (32*i)) % base
def extra (code i : ℕ) := (code >>> (32*i+16)) % base

def execute (code : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, w, v, b => (w,v.headD cash,b)
  | j+1, w, v, b =>
    let a := choice code j
    let k := extra code j
    let u := shift a w k v
    if 2*a < base ∧ level u = true then
      execute code j (w+(k+1)) u (scaled a k b)
    else (0,cash,0)

def replay (t blocks code : ℕ) := execute code blocks 0 (List.replicate t 0) saving

lemma execute_ok (code : ℕ) (p : Portfolio t w (tally v) cash saving b)
    {M y r : ℕ} (e : execute code j w v b = (M,y,r)) (pos : 0 < r) :
    ∃ z, Portfolio t M (tally z) cash saving r ∧ z.headD cash = y := by
  induction j generalizing w v b with
  | zero =>
    simp only [execute,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨v,p,rfl⟩
  | succ j ih =>
    rw [execute] at e
    split at e
    next ok => exact ih (through p ok.1 ok.2) e
    next =>
      simp only [Prod.mk.injEq] at e
      omega

theorem certificate {M y r code : ℕ} (e : replay t j code = (M,y,r)) (pos : 0 < r)
    {n : ℕ} [NeZero n] (size : n ≤ M) (room : M*y < 2*cash) :
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ deficiency B t ∧
      (r:ℝ)*((BD.M n:ℝ)*(2*cash-(M:ℝ)*y)) ≤ saving*(vol B*(2*cash)) := by
  obtain ⟨v,good,hv⟩ := execute_ok code (start_list t) e pos
  have room' : (M:ℝ)*y < 2*(cash:ℝ) := by exact_mod_cast room
  have ve : tally v 0 = y := congrArg (Nat.cast (R:=ℝ)) hv
  have cmp : (n:ℝ)*tally v 0 ≤ (M:ℝ)*y := by rw [ve];gcongr
  obtain ⟨B,b,d,df,hB⟩ := good.start size (cmp.trans_lt room')
  exact ⟨B,b,d,df,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left cmp _) (M_pos n).le) (Nat.cast_nonneg _)).trans hB⟩

end DP
end
end BD.Optim.Flex
