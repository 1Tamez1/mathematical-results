import Constants.Spanning

/-! Packing disjoint coordinate bases. Starting at a largest partial
packing, allow any exchange using a single free label. A label that can
ever be free lies in the span of the reachable part of every color. -/
namespace BD.Optim.Packing
open Matrix Module Finset Submodule
open scoped Classical BigOperators Function
noncomputable section
set_option linter.unusedSectionVars false
variable {X V K : Type} [Fintype X] [DecidableEq X] [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {v : X → V} {s r b : Finset X} {d h : ℕ}
variable {S T : Fin h → Finset X} {x : X}

def Good (K : Type) [Field K] [Module K V] (v : X → V) (S : Fin h → Finset X) :=
  Pairwise (Disjoint on S) ∧ ∀ i, Free K v (S i)

def count (S : Fin h → Finset X) := ∑ i, (S i).card

def Best (K : Type) [Field K] [Module K V] (v : X → V) (S : Fin h → Finset X) :=
  Good K v S ∧ ∀ T : Fin h → Finset X, Good K v T → count T ≤ count S

lemma exists_best (K : Type) [Field K] [Module K V] [FiniteDimensional K V] (v : X → V) (h : ℕ) :
    ∃ S : Fin h → Finset X, Best K v S := by
  let B := univ.filter (Good K v (h:=h))
  have ne : B.Nonempty := by
    refine ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun _ _ _ => disjoint_empty_left _,?_⟩⟩
    intro i
    unfold Free
    rw [hull_empty,finrank_bot,card_empty]
  obtain ⟨S,hs,e⟩ := B.exists_max_image count ne
  exact ⟨S,(mem_filter.mp hs).2,fun T t => e T (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

def Loose (S : Fin h → Finset X) (x : X) := ∀ i, x ∉ S i

def Step (K : Type) [Field K] [Module K V] (v : X → V) (S T : Fin h → Finset X) :=
  Best K v T ∧ ∃ x, Loose S x ∧ ∀ i, T i ⊆ insert x (S i)

abbrev Chain (K : Type) [Field K] [Module K V] (v : X → V) :=
  Relation.ReflTransGen (Step K (h:=h) v)

def mobile (K : Type) [Field K] [Module K V] (v : X → V) (S : Fin h → Finset X) :=
  univ.filter fun x => ∃ T, Chain K v S T ∧ Loose T x

lemma movable (p : Chain K v S T) (hx : Loose T x) : x ∈ mobile K v S :=
  mem_filter.mpr ⟨mem_univ _,_,p,hx⟩

lemma maintain (g : Best K v S) (p : Chain K v S T) : Best K v T := by
  induction p with
  | refl => exact g
  | tail _ u _ => exact u.1

lemma change_color (g : Best K v T) (a : Loose T x) {i : Fin h}
    (f : Free K v b) (e : b ⊆ insert x (T i)) (large : (T i).card ≤ b.card) :
    Step K v T (Function.update T i b) ∧ b.card = (T i).card := by
  let U := Function.update T i b
  have one : U i = b := Function.update_self ..
  have off (j) (ne : j ≠ i) : U j = T j := Function.update_of_ne ne _ _
  have sub (j) : U j ⊆ insert x (T j) := by
    by_cases hj : j = i
    · subst j;rw [one];exact e
    rw [off j hj];exact subset_insert _ _
  have gg : Good K v U := by
    constructor
    · intro j k jk
      apply disjoint_left.mpr
      intro y hy hz
      have u : y ∈ U j := hy
      have t : y ∈ U k := hz
      have ne : y ≠ x := by
        rintro rfl
        by_cases ji : j = i
        · rw [off _ ((fun e => jk (ji.trans e.symm)) : k ≠ i)] at t; exact a _ t
        rw [off _ ji] at u; exact a _ u
      exact disjoint_left.mp (g.1.1 jk) ((mem_insert.mp (sub j u)).resolve_left ne)
        ((mem_insert.mp (sub k t)).resolve_left ne)
    intro j
    by_cases ji : j = i
    · subst j; rw [one];exact f
    rw [off _ ji];exact g.1.2 j
  have same : count U + (T i).card = count T + b.card := by
    unfold count
    rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase univ (fun j => (T j).card) (mem_univ i),one]
    have eq : ∑ j ∈ univ.erase i, (U j).card = ∑ j ∈ univ.erase i, (T j).card :=
      sum_congr rfl fun j hj => by rw [off _ (mem_erase.mp hj).1]
    rw [eq];omega
  have z := g.2 U gg
  have rev : count T ≤ count U := by omega
  exact ⟨⟨⟨gg,fun D gd => (g.2 D gd).trans rev⟩,x,a,sub⟩,by omega⟩

end
end BD.Optim.Packing
