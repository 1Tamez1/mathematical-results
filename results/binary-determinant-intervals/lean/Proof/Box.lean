import Proof.Failures

/-! Uniform integer boxes. One quotient pivot costs at most one residue
class, even if the other coordinates have already been exposed. -/
namespace BD
open Finset Matrix Module
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {X Ω : Type} [Fintype X] [DecidableEq X] [Fintype Ω] {T : ℕ} [NeZero T]
  {p : Nat.Primes}

def unpack (w : X → Fin T) : X → ℤ := fun i => (w i).val
def atom (T p : ℕ) : ℝ := ((T/p : ℕ) + 1 : ℝ) / T

lemma atom_nn (T p : ℕ) : 0 ≤ atom T p := by unfold atom; positivity

lemma atom_le (T : ℕ) [NeZero T] (p : Nat.Primes) :
    atom T p ≤ 1/(p:ℕ) + 1/(T:ℝ) := by
  have hp : (0:ℝ) < (p:ℕ) := by exact_mod_cast p.property.pos
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  have e := Nat.div_mul_le_self T (p:ℕ)
  unfold atom
  rw [add_div]
  apply add_le_add_right
  rw [div_le_div_iff₀ ht hp,one_mul]
  exact_mod_cast e

lemma atom_large (h : T < p.val) : atom T p = 1/(T:ℝ) := by simp [atom,Nat.div_eq_of_lt h]

lemma pr_card (P : Ω → Prop) : pr P = ((univ.filter P).card:ℝ) / Fintype.card Ω := by
  rw [pr,Fintype.expect_eq_sum_div_card]
  simp [flag]

lemma pr_unique {P : Fin T → Prop} (h : ∀ a b, P a → P b → a = b) :
    pr P ≤ 1/(T:ℝ) := by
  rw [pr_card,Fintype.card_fin]
  have c : (univ.filter P).card ≤ 1 :=
    card_le_one.mpr (fun x hx y hy => h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  exact div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)

lemma pr_residue {P : Fin T → Prop} (p : Nat.Primes)
    (h : ∀ a b, P a → P b → (a.val : PF p) = (b.val : PF p)) : pr P ≤ atom T p := by
  rw [pr_card,Fintype.card_fin,atom]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bd : (univ.filter P).card ≤ T/p.val + 1 := by
    rw [← card_range (T/p.val+1)]
    apply card_le_card_of_injOn (fun a : Fin T => a.val / p.val)
    · intro a _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right a.isLt.le))
    intro a ha b hb eq
    have e : (a.val : ZMod p.val) = (b.val : ZMod p.val) :=
      h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have md : a.val % p.val = b.val % p.val := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    ext
    exact (Nat.mod_add_div a.val p.val).symm.trans
      ((congrArg₂ (·+·) md (congrArg (p.val * ·) eq)).trans (Nat.mod_add_div _ _))
  exact_mod_cast bd

lemma unpack_delta (w : X → Fin T) (i : X) (a b : Fin T) :
    unpack (Function.update w i a) - unpack (Function.update w i b) =
      Pi.single i ((a.val:ℤ)-b.val) := by
  ext j
  by_cases e : j = i <;> simp [e,unpack,Pi.single_apply]

lemma vec_delta (w : X → Fin T) (i : X) (a b : Fin T) (p : Nat.Primes) :
    vec (PF p) (unpack (Function.update w i a)) - vec (PF p) (unpack (Function.update w i b)) =
      ((a.val:PF p)-b.val) • axis (PF p) i := by
  rw [← vec_sub,unpack_delta,vec_single,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

lemma outside_exists {K : Type} [Field K] (V : Submodule K (X → K))
    (h : finrank K V < Fintype.card X) : ∃ i, axis K i ∉ V := by
  have n : 0 < (outside V).card := by have := outside_bound V; omega
  obtain ⟨i,hi⟩ := card_pos.mp n
  exact ⟨i,mem_outside.mp hi⟩

theorem box_bound (V : Submodule (PF p) (X → PF p)) (d : ℕ)
    (h : finrank (PF p) V + d ≤ Fintype.card X) :
    pr (fun w : X → Fin T => vec (PF p) (unpack w) ∈ V) ≤ (atom T p)^d := by
  induction d generalizing V with
  | zero => rw [pow_zero]; exact pr_le _
  | succ d ih =>
    obtain ⟨i,hi⟩ := outside_exists V (by omega)
    let W := grow V (axis (PF p) i)
    have e : finrank (PF p) W + d ≤ Fintype.card X := by
      unfold W; rw [rank_grow hi]; omega
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih W e) (atom_nn _ _))
    apply pr_cut i
    · intro w x hx
      have hh := vec_delta w i (w i) x p
      rw [Function.update_eq_self] at hh
      have hv : vec (PF p) (unpack w) - vec (PF p) (unpack (Function.update w i x)) ∈ W := by
        rw [hh]; exact W.smul_mem _ (mem_grow _ _)
      exact (W.sub_mem_iff_left (le_grow _ _ hx)).mp hv
    intro w _
    apply pr_residue p
    intro a b ha hb
    have ht := V.sub_mem ha hb
    rw [vec_delta] at ht
    by_contra hn
    exact hi ((V.smul_mem_iff (sub_ne_zero.mpr hn)).mp ht)

lemma box_entry_bound (w : X → Fin T) (i : X) : |unpack w i| ≤ T := by
  simp [unpack]


end
end BD
