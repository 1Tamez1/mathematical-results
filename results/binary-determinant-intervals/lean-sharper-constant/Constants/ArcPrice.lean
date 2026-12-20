import Constants.ArcMenu

/-! The best enabled moment is used at each rank. Per-coordinate
prices are nondecreasing as the rank increases. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped ComplexConjugate
variable {p T i j k d : ℕ}


def atom (T p d : ℕ) :=
  if canUse T p d 3 then sixth T
  else if canUse T p d 2 then fourth T else (hits T p,T)

def quot (x : ℕ × ℕ) := (x.1:ℝ)/(x.2:ℝ)
def value (T p d : ℕ) := quot (atom T p d)

lemma fourth_pos (a : 0 < T) : 0 < (fourth T).2 := by simp [fourth];positivity
lemma sixth_pos (a : 0 < T) : 0 < (sixth T).2 := by simp [sixth];positivity
lemma atom_pos (a : 0 < T) : 0 < (atom T p d).2 := by
  unfold atom
  split_ifs
  · exact sixth_pos a
  · exact fourth_pos a
  exact a

lemma frac_compare {x y : ℕ × ℕ} (a : 0 < x.2) (b : 0 < y.2)
    (e : x.1*y.2 ≤ y.1*x.2) : quot x ≤ quot y := by
  unfold quot
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast e)

lemma chain_four (p : ℕ) (a : 0 < T) (s : T ≤ 18) :
    quot (sixth T) ≤ quot (fourth T) ∧ quot (fourth T) ≤ risk T p := by
  have t := (tabulate a s).2.2
  refine ⟨frac_compare (sixth_pos a) (fourth_pos a) t.1,?_⟩
  apply frac_compare (y:=(hits T p,T)) (fourth_pos a) a
  exact t.2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

lemma value_coarse (a : 0 < T) : value T p d ≤ risk T p := by
  unfold value atom
  split
  next h =>
    rw [canUse,decide_eq_true_eq] at h
    exact (chain_four p a h.2.1).1.trans (chain_four p a h.2.1).2
  split
  next h =>
    rw [canUse,decide_eq_true_eq] at h
    exact (chain_four p a h.2.1).2
  exact le_rfl

lemma value_next (a : 0 < T) : value T p d ≤ value T p (d+1) := by
  unfold value
  unfold atom
  by_cases f : canUse T p (d+1) 3
  · rw [if_pos f,if_pos (can_drop f (Or.inr rfl))]
  rw [if_neg f]
  by_cases t : canUse T p (d+1) 2
  · rw [if_pos t,if_pos (can_drop t (Or.inl rfl))]
    rw [canUse,decide_eq_true_eq] at t
    split
    · exact (chain_four p a t.2.1).1
    exact le_rfl
  rw [if_neg t]
  exact value_coarse a

lemma value_nn (T p d : ℕ) : 0 ≤ value T p d := by unfold value quot;positivity

lemma value_le (a : 0 < T) : value T p d ≤ 1 := by
  apply (value_coarse a).trans
  exact div_le_one_of_le₀ (by exact_mod_cast (show hits T p ≤ T by
    unfold hits; have := Nat.div_le_self (T-1) p;omega)) (by positivity)

lemma value_raw (a : 0 < T) : (atom T p d).1 ≤ (atom T p d).2 := by
  have h := value_le (d:=d) (p:=p) a
  have z := atom_pos (d:=d) (p:=p) a
  rw [value,quot,div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}

lemma table_clash [NeZero T] (b : Binary A) (nz : A.det ≠ 0) (p : Nat.Primes)
    (hd : d ≤ defect A p) (index : j ≤ p.val) (mode : k=2 ∨ k=3)
    (ok : canUse T j d k) {pair : ℕ × ℕ} (agree : agrees T k pair)
    (pos : 0 < pair.2) : pr (clash T A p) ≤ quot pair ^ d := by
  have rate := (can_allows ok mode).raise index
  rw [canUse,decide_eq_true_eq] at ok
  have eq := collision_limit (NeZero.pos T) (ok.2.2.1.trans index) le_rfl
  have h := packed_clash (T:=T) b nz p hd rate (by omega)
  rw [eq] at h
  have g : (collisions T (k*(T-1)+1) k:ℝ)/(T:ℝ)^(2*k) = quot pair := by
    have pt := NeZero.pos T
    unfold quot
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast
      (show collisions T (k*(T-1)+1) k * pair.2 = pair.1*T^(2*k) from agree))
  rwa [g] at h

theorem value_clash [NeZero T] (b : Binary A) (nz : A.det ≠ 0) (p : Nat.Primes)
    (hd : d ≤ defect A p) (index : j ≤ p.val) (coarse : risk T j = risk T p.val) :
    pr (clash T A p) ≤ value T j d ^ d := by
  have pt := NeZero.pos T
  unfold value atom
  split
  next ok =>
    apply table_clash b nz p hd index (Or.inr rfl) ok _ (sixth_pos pt)
    rw [canUse,decide_eq_true_eq] at ok
    exact (tabulate pt ok.2.1).2.1
  split
  next ok =>
    apply table_clash b nz p hd index (Or.inl rfl) ok _ (fourth_pos pt)
    rw [canUse,decide_eq_true_eq] at ok
    exact (tabulate pt ok.2.1).1
  change _ ≤ risk T j ^ d
  rw [coarse]
  exact clash_bound _ hd


end
end BD.Optim.Flex
