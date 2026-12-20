import Constants.Tapered

/-! Uniform alphabets, with exact ceiling atoms and a binary first tier. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

def shift (T : ℕ) := if T = 2 then 0 else T/2
def digitAt (j : Fin T) : ℤ := (j.val:ℤ) - shift T
def lineBox (w : X → Fin T) : X → ℤ := fun i => digitAt (w i)

lemma digitAt_bound (j : Fin T) : |digitAt j| ≤ ((T/2:ℕ):ℤ) := by
  have := j.isLt
  unfold digitAt shift;rw [abs_le]
  split <;> omega

lemma digitAt_bits (j : Fin 2) : Bit (digitAt j) := by
  have := j.isLt; unfold digitAt shift Bit; simp;omega

def hits (T p : ℕ) := (T-1)/p+1
def risk (T p : ℕ) : ℝ := (hits T p:ℝ)/T

lemma risk_nonneg (T p : ℕ) : 0 ≤ risk T p := by unfold risk;positivity

lemma risk_le (p : Nat.Primes) [NeZero T] : risk T p.val ≤ 1 := by
  have hn := NeZero.pos T
  have h : hits T p.val ≤ T := by
    unfold hits; have := Nat.div_le_self (T-1) p.val;omega
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

lemma tight_residue [NeZero T] {P : Fin T → Prop} (p : Nat.Primes)
    (h : ∀ a b, P a → P b → (a.val : PF p) = (b.val : PF p)) : pr P ≤ risk T p.val := by
  rw [pr_card,Fintype.card_fin,risk]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bd : (univ.filter P).card ≤ hits T p.val := by
    unfold hits
    rw [← card_range ((T-1)/p.val+1)]
    apply card_le_card_of_injOn (fun a : Fin T => a.val / p.val)
    · intro a _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := a.isLt;omega)))
    intro a ha b hb eq
    have e : (a.val : ZMod p.val) = (b.val : ZMod p.val) :=
      h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have md : a.val % p.val = b.val % p.val := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    ext
    exact (Nat.mod_add_div a.val p.val).symm.trans
      ((congrArg₂ (·+·) md (congrArg (p.val * ·) eq)).trans (Nat.mod_add_div _ _))
  exact_mod_cast bd

lemma line_delta (w : X → Fin T) (i : X) (a b : Fin T) (p : Nat.Primes) :
    vec (PF p) (lineBox (Function.update w i a)) - vec (PF p) (lineBox (Function.update w i b)) =
      ((a.val:PF p)-b.val) • axis (PF p) i := by
  ext j
  by_cases e : j = i <;> simp [e,lineBox,digitAt,vec,axis]

theorem tight_bound {p : Nat.Primes} [NeZero T] (V : Submodule (PF p) (X → PF p)) (d : ℕ)
    (h : finrank (PF p) V + d ≤ Fintype.card X) :
    pr (fun w : X → Fin T => vec (PF p) (lineBox w) ∈ V) ≤ (risk T p.val)^d := by
  induction d generalizing V with
  | zero => rw [pow_zero]; exact pr_le _
  | succ d ih =>
    obtain ⟨i,hi⟩ := outside_exists V (by omega)
    let W := grow V (axis (PF p) i)
    have e : finrank (PF p) W + d ≤ Fintype.card X := by
      unfold W; rw [rank_grow hi]; omega
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih W e) (risk_nonneg _ _))
    apply pr_cut i
    · intro w x hx
      have hh := line_delta w i (w i) x p
      rw [Function.update_eq_self] at hh
      have hv : vec (PF p) (lineBox w) - vec (PF p) (lineBox (Function.update w i x)) ∈ W := by
        rw [hh]; exact W.smul_mem _ (mem_grow _ _)
      exact (W.sub_mem_iff_left (le_grow _ _ hx)).mp hv
    intro w _
    apply tight_residue p
    intro a b ha hb
    have ht := V.sub_mem ha hb
    rw [line_delta] at ht
    by_contra hn
    exact hi ((V.smul_mem_iff (sub_ne_zero.mpr hn)).mp ht)

def clash (T : ℕ) (A : Matrix X X ℤ) (p : Nat.Primes) (w : X → Fin T) :=
  vec (PF p) (lineBox w) ∈ rspace (PF p) A

lemma clash_bound [NeZero T] (p : Nat.Primes) (h : d ≤ defect A p) :
    pr (clash T A p) ≤ risk T p.val ^ d :=
  tight_bound (p:=p) _ _ ((Nat.add_le_add_left h _).trans (dim_rowTests A p))

end
end BD.Optim.Flex
