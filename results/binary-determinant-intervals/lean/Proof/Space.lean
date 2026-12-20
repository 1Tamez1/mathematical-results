import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Presentation.Cofactor

/-! Row spans and the coordinates still effective in a quotient. -/
namespace BD
open Finset Module Submodule Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X I : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]

def vec (K : Type) [Field K] (x : X → ℤ) : X → K := fun i => x i
@[simp] lemma vec_add (x y : X → ℤ) : vec K (x+y) = vec K x + vec K y := by
  ext; simp [vec]
@[simp] lemma vec_sub (x y : X → ℤ) : vec K (x-y) = vec K x - vec K y := by
  ext; simp [vec]
@[simp] lemma vec_zero : vec K (0 : X → ℤ) = 0 := by ext; simp [vec]
@[simp] lemma vec_one : vec K (1 : X → ℤ) = 1 := by ext; simp [vec]

def axis (K : Type) [Field K] (i : X) : X → K := Pi.single i 1
@[simp] lemma vec_single (i : X) (z : ℤ) :
    vec K (Pi.single i z) = (z : K) • axis K i := by
  ext j
  by_cases e : j = i <;> simp [vec,axis,Pi.single_apply,e]

def grow (V : Submodule K (X → K)) (v : X → K) : Submodule K (X → K) :=
  V ⊔ span K {v}
lemma grow_le {U V : Submodule K (X → K)} {v : X → K} :
    grow U v ≤ V ↔ U ≤ V ∧ v ∈ V := by rw [grow,sup_le_iff,span_singleton_le_iff_mem]
lemma le_grow (V : Submodule K (X → K)) (v : X → K) : V ≤ grow V v := le_sup_left
lemma mem_grow (V : Submodule K (X → K)) (v : X → K) : v ∈ grow V v :=
  (grow_le.mp le_rfl).2

lemma rank_grow_le (V : Submodule K (X → K)) (v : X → K) :
    finrank K (grow V v) ≤ finrank K V + 1 := by
  by_cases e : v = 0
  · exact (finrank_mono (grow_le.mpr ⟨le_rfl, e.symm ▸ V.zero_mem⟩ :
      grow V v ≤ V)).trans (Nat.le_succ _)
  have h := finrank_sup_add_finrank_inf_eq V (span K {v})
  rw [finrank_span_singleton e] at h
  unfold grow
  omega

lemma rank_grow {V : Submodule K (X → K)} {v : X → K} (h : v ∉ V) :
    finrank K (grow V v) = finrank K V + 1 := by
  have t := finrank_lt_finrank_of_lt (lt_of_le_not_ge (le_grow V v) (fun u => h (grow_le.mp u).2))
  exact le_antisymm (rank_grow_le V v) t

/-- Eliminate an arbitrary list of integer rows by spanning over K. -/
def rows (K : Type) [Field K] (A : I → X → ℤ) (s : Finset I) : Submodule K (X → K) :=
  span K ((fun i => vec K (A i)) '' (s : Set I))

lemma rows_le {A : I → X → ℤ} {s : Finset I} {V : Submodule K (X → K)} :
    rows K A s ≤ V ↔ ∀ i ∈ s, vec K (A i) ∈ V := by
  rw [rows,span_le]
  exact ⟨fun h i hi => h ⟨i,hi,rfl⟩,by rintro h _ ⟨i,hi,rfl⟩; exact h i hi⟩

lemma mem_rows {A : I → X → ℤ} {s : Finset I} {i : I} (h : i ∈ s) :
    vec K (A i) ∈ rows K A s := rows_le.mp le_rfl i h
lemma rows_mono {A : I → X → ℤ} {s t : Finset I} (h : s ⊆ t) :
    rows K A s ≤ rows K A t := rows_le.mpr fun _ hi => mem_rows (h hi)
lemma rows_congr {A B : I → X → ℤ} {s : Finset I} (h : ∀ i ∈ s, A i = B i) :
    rows K A s = rows K B s := by
  apply le_antisymm <;> apply rows_le.mpr <;> intro i hi
  · rw [h i hi]; exact mem_rows hi
  rw [← h i hi]; exact mem_rows hi
@[simp] lemma rows_empty (A : I → X → ℤ) : rows K A ∅ = ⊥ := by simp [rows]
lemma rows_insert [DecidableEq I] (A : I → X → ℤ) (s : Finset I) (i : I) :
    rows K A (insert i s) = grow (rows K A s) (vec K (A i)) := by
  simp only [rows,coe_insert,Set.image_insert_eq,span_insert,grow,sup_comm]
lemma rows_rank_le (A : I → X → ℤ) (s : Finset I) :
    finrank K (rows K A s) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [rows_insert,card_insert_of_notMem hi]
    exact (rank_grow_le _ _).trans (Nat.add_le_add_right ih _)

def outside (V : Submodule K (X → K)) := univ.filter (fun i => axis K i ∉ V)

@[simp] lemma mem_outside {V : Submodule K (X → K)} {i : X} :
    i ∈ outside V ↔ axis K i ∉ V := by simp [outside]

lemma outside_bound (V : Submodule K (X → K)) :
    Fintype.card X ≤ finrank K V + (outside V).card := by
  let W := span K ((axis K) '' (↑(outside V) : Set X))
  have w : finrank K W ≤ (outside V).card := by
    have q : W = rows K (fun i : X => Pi.single i 1) (outside V) := by
      simp [W,rows]
    rw [q]; exact rows_rank_le _ _
  have top : V ⊔ W = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K X).span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Pi.basisFun_apply]
    by_cases h : axis K i ∈ V
    · exact (show V ≤ V ⊔ W from le_sup_left) h
    exact (show W ≤ V ⊔ W from le_sup_right)
      (subset_span (Set.mem_image_of_mem _ (mem_outside.mpr h)))
  have d := finrank_sup_add_finrank_inf_eq V W
  rw [top,finrank_top,finrank_pi] at d
  omega

/-- Even after fewer than l further pivots, at least m coordinates survive. -/
def Spread (V : Submodule K (X → K)) (m l : ℕ) :=
  ∀ W : Submodule K (X → K), V ≤ W → finrank K W < finrank K V + l →
    m ≤ (outside W).card

lemma Spread.now {V : Submodule K (X → K)} {m l : ℕ} (h : Spread V m (l+1)) :
    m ≤ (outside V).card := h V le_rfl (by omega)
lemma Spread.grow {V : Submodule K (X → K)} {m l : ℕ}
    (h : Spread V m (l+1)) (v : X → K) : Spread (BD.grow V v) m l := by
  intro W sub rk
  exact h W ((le_grow _ _).trans sub) (by have := rank_grow_le V v; omega)

lemma spread_one {V : Submodule K (X → K)} {m : ℕ}
    (h : m ≤ (outside V).card) : Spread V m 1 := by
  intro W sub rk
  have eq : V = W := sub.eq_or_lt.resolve_right
    (fun t => by have := finrank_lt_finrank_of_lt t; omega)
  rwa [← eq]

end
end BD
