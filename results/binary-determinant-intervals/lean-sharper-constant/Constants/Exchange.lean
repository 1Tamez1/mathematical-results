import Constants.Partition

/-! The exchange obstruction produces a set meeting the claimed rank
inequality with equality or in the opposite direction. -/
namespace BD.Optim.Packing
open Matrix Module Finset Submodule
open scoped Classical BigOperators Function
noncomputable section
set_option linter.unusedSectionVars false
variable {X V K : Type} [Fintype X] [DecidableEq X] [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {v : X → V} {s r b : Finset X} {d h : ℕ}
variable {S T : Fin h → Finset X} {x : X}

lemma loose_mem (g : Best K v S) (p : Chain K v S T) (a : Loose T x) (i : Fin h) :
    v x ∈ hull K v (T i ∩ mobile K v S) := by
  let R := mobile K v S
  let D := insert x (T i ∩ R)
  have f := maintain g p
  have z := f.1.2 i
  by_contra no
  have free : Free K v D := (z.restrict inter_subset_left).more no
  obtain ⟨b,db,bd,fb,c⟩ := expand free (T i)
  have large : (T i).card ≤ b.card := by
    rw [←c,←show finrank K (hull K v (T i)) = _ from z]
    exact finrank_mono (subset subset_union_right)
  have small : b ⊆ insert x (T i) := bd.trans
    (union_subset (insert_subset_insert _ inter_subset_left) (subset_insert _ _))
  obtain ⟨jump,bc⟩ := change_color f a fb small large
  have cover : T i ⊆ b := by
    intro y hy
    by_contra hyb
    have l : Loose (Function.update T i b) y := by
      intro j
      by_cases ji : j = i
      · subst j; simpa using hyb
      rw [Function.update_of_ne ji]
      exact fun q => disjoint_left.mp (f.1.1 ji) q hy
    exact hyb (db (mem_insert_of_mem (mem_inter.mpr ⟨hy,movable (p.tail jump) l⟩)))
  have eq := eq_of_subset_of_card_le cover bc.le
  exact a i (eq.symm ▸ db (mem_insert_self _ _))

lemma stable (g : Best K v S) (p : Chain K v S T) (i : Fin h) :
    hull K v (T i ∩ mobile K v S) ≤ hull K v (S i ∩ mobile K v S) := by
  induction p with
  | refl => exact le_rfl
  | @tail U T q step ih =>
    obtain ⟨x,hx,h⟩ := step.2
    apply hull_le.mpr
    intro y hy
    obtain ⟨m,r⟩ := mem_inter.mp hy
    apply ih
    rcases mem_insert.mp (h i m) with rfl|b
    · exact loose_mem g q hx _
    exact elim (mem_inter.mpr ⟨b,r⟩)

lemma reach_span (g : Best K v S) (i : Fin h) :
    finrank K (hull K v (mobile K v S)) ≤ (S i ∩ mobile K v S).card := by
  refine le_trans (finrank_mono ?_) (card_bound K v (S i ∩ mobile K v S))
  apply hull_le.mpr
  intro x hx
  obtain ⟨U,p,l⟩ := (mem_filter.mp hx).2
  exact stable g p i (loose_mem g p l i)

lemma pressure (g : Best K v S) :
    ((mobile K v S)ᶜ).card + h * finrank K (hull K v (mobile K v S)) ≤ count S := by
  let R := mobile K v S
  have a : Rᶜ ⊆ univ.biUnion (fun i => S i \ R) := by
    intro x hx
    by_contra no
    apply mem_compl.mp hx
    refine movable Relation.ReflTransGen.refl ?_
    intro i hi
    exact no (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,mem_compl.mp hx⟩⟩)
  have b := (card_le_card a).trans card_biUnion_le
  have c := sum_le_sum (s:=univ) (fun i _ => reach_span g i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at c
  apply (Nat.add_le_add b c).trans
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => (card_sdiff_add_card_inter (S i) R).le

/-- The basis packing criterion, proved by single-label exchanges. -/
theorem pack (dim : finrank K V = d)
    (test : ∀ s, h*d ≤ (sᶜ : Finset X).card + h * finrank K (hull K v s)) :
    ∃ S : Fin h → Finset X, Pairwise (Disjoint on S) ∧
        ∀ i, (S i).card = d ∧ hull K v (S i) = ⊤ := by
  obtain ⟨S,g⟩ := exists_best K v h
  have large := (test _).trans (pressure g)
  have bound (j) : (S j).card ≤ d := by
    rw [←dim,←show finrank K (hull K v (S j)) = _ from g.1.2 j]
    exact finrank_le _
  refine ⟨S,g.1.1,fun i => ?_⟩
  have eq : (S i).card = d := by
    by_contra n
    have low : (S i).card < d := lt_of_le_of_ne (bound i) n
    have strict : count S < ∑ _j : Fin h, d :=
      sum_lt_sum (fun j _ => bound j) ⟨i,mem_univ _,low⟩
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at strict
    exact strict.not_ge large
  exact ⟨eq,eq_top_of_finrank_eq (by rw [dim,←eq];exact g.1.2 i)⟩


end
end BD.Optim.Packing
