import Proof.Adjoin

/-! Single columns and one pair kill the residual deficiency.
Primes larger than the box are charged only for an indicated finite list. -/
namespace BD
open Finset Matrix Module Submodule
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section
variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X] {T : ℕ} [NeZero T]

lemma voucher {c T : ℕ} (ht : 0 < T) (h : 64*c ≤ T) : (c:ℝ)*(1/(T:ℝ)) ≤ 1/64 := by
  have v : (0:ℝ) < T := by exact_mod_cast ht
  have b : (64:ℝ)*c ≤ T := by exact_mod_cast h
  field_simp
  linarith

lemma large_union [Nonempty Ω] (S : Finset Nat.Primes) (list : 64*S.card ≤ T) (g : Nat.Primes → Ω → Prop)
    (bound : ∀ p ∈ S, T < p.val → pr (g p) ≤ 1/(T:ℝ)) :
    pr (fun w => ∃ p ∈ S, T < p.val ∧ g p w) ≤ 1/64 := by
  apply le_trans _ (voucher (NeZero.pos _) list)
  apply pr_index
  intro p hp
  by_cases e : T < p.val
  · exact (pr_mono (fun _ hw => hw.2)).trans (bound p hp e)
  rw [pr_false (fun _ hw => e hw.1)]
  positivity

lemma square_atom_large {p : Nat.Primes} (h : T < p.val) :
    atom T p.val ^ 2 ≤ 1/(T:ℝ) := by
  rw [atom_large h]
  exact pow_le_of_le_one (by positivity)
    (div_le_self (by norm_num) (by exact_mod_cast NeZero.pos T)) (by decide)

lemma pr_both (P : Ω → Prop) :
    pr (fun z : Ω × Ω => P z.1 ∧ P z.2) = pr P ^ 2 := by
  rw [pr,avg_prod,sq,pr,expect_mul]
  apply expect_congr rfl
  intro w _
  rw [mul_expect]
  apply expect_congr rfl
  intro v _
  by_cases hw : P w <;> simp [hw,flag]

def pairFails (V : Spaces X) (p : Nat.Primes) (w : (X → Fin T) × (X → Fin T)) :=
  V p ≠ ⊤ ∧ vec (PF p) (unpack w.1) ∈ V p ∧ vec (PF p) (unpack w.2) ∈ V p

lemma pair_fails_bound (V : Spaces X) (p : Nat.Primes) :
    pr (pairFails (T:=T) V p) ≤ atom T p.val ^ 2 := by
  by_cases full : V p = ⊤
  · rw [pr_false (fun _ h => h.1 full)]
    positivity
  have lt := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr full)
  rw [finrank_top,finrank_pi] at lt
  have hp := box_bound (T:=T) (V p) 1 lt
  rw [pow_one] at hp
  apply le_trans _ (pow_le_pow_left₀ (pr_nn _) hp 2)
  rw [← pr_both]
  exact pr_mono fun _ h => h.2

def column_pair (w : (X → Fin T) × (X → Fin T)) : Matrix X Bool ℤ :=
  of (fun i j => if j then unpack w.1 i else unpack w.2 i)

def column_single (w : X → Fin T) : Matrix X Unit ℤ := of (fun i _ => unpack w i)

lemma pair_frequency (V : Spaces X) (ht : 65536 ≤ T) (S : Finset Nat.Primes)
    (list : 64*S.card ≤ T) (covers : ∀ p, V p ≠ ⊤ → p ∈ S) :
    1/16 ≤ pr (fun w : (X → Fin T) × (X → Fin T) =>
      let C := column_pair w
      (∀ i j, |C i j| ≤ T) ∧
      ∀ p, V p ≠ ⊤ → V p < V p ⊔ rspace (PF p) Cᵀ) := by
  have small := pr_sieve ht (pairFails V) (fun p _ => pair_fails_bound _ p)
  have large := large_union S list (pairFails (T:=T) V)
    (fun p _ e => (pair_fails_bound _ _).trans (square_atom_large e))
  have bad : pr (fun w : (X → Fin T) × (X → Fin T) => ∃ p, pairFails V p w) ≤ 15/16 := by
    apply le_trans _ (show (7:ℝ)/8+1/64 ≤ 15/16 by norm_num)
    apply le_trans _ (add_le_add small large)
    apply le_trans _ (pr_or _ _)
    apply pr_mono
    rintro w ⟨p,hp⟩
    rcases le_or_gt p.val T with e|e
    · exact Or.inl ⟨p,e,hp⟩
    exact Or.inr ⟨p,covers p hp.1,e,hp⟩
  apply pr_good bad
  intro w good
  let C := column_pair w
  refine ⟨?_,?_⟩
  · intro i j
    cases j
    · exact box_entry_bound w.2 i
    exact box_entry_bound w.1 i
  intro p h
  apply lt_of_le_not_ge le_sup_left
  intro sub
  have u : rspace (PF p) Cᵀ ≤ V p := le_sup_right.trans sub
  exact good ⟨p,h,u (row_in _ Cᵀ true),u (row_in _ Cᵀ false)⟩

lemma select_pair (V : Spaces X) (ht : 65536 ≤ T) (S : Finset Nat.Primes)
    (list : 64*S.card ≤ T) (covers : ∀ p, V p ≠ ⊤ → p ∈ S) :
    ∃ C : Matrix X Bool ℤ, (∀ i j, |C i j| ≤ T) ∧
      ∀ p, V p ≠ ⊤ → V p < V p ⊔ rspace (PF p) Cᵀ := by
  obtain ⟨w,bd,h⟩ := pr_exists_pos (lt_of_lt_of_le (by norm_num)
    (pair_frequency V ht S list covers))
  exact ⟨column_pair w,bd,h⟩

lemma single_frequency (V : Spaces X) (ht : 65536 ≤ T) (S : Finset Nat.Primes)
    (list : 64*S.card ≤ T) (covers : ∀ p, V p ≠ ⊤ → p ∈ S) :
    1/16 ≤ pr (fun w : X → Fin T =>
      let C := column_single w
      (∀ i j, |C i j| ≤ T) ∧
      ∀ p, finrank (PF p) (V p)+2 ≤ Fintype.card X → V p < V p ⊔ rspace (PF p) Cᵀ) := by
  let g (p : Nat.Primes) (w : X → Fin T) :=
    finrank (PF p) (V p)+2 ≤ Fintype.card X ∧ vec (PF p) (unpack w) ∈ V p
  have b (p) : pr (g p) ≤ atom T p.val ^ 2 := by
    by_cases h : finrank (PF p) (V p)+2 ≤ Fintype.card X
    · exact (pr_mono (fun _ hw => hw.2)).trans (box_bound _ _ h)
    rw [pr_false (fun _ hw => h hw.1)]
    positivity
  have small := pr_sieve ht g (fun p _ => b p)
  have large := large_union S list g (fun p _ e => (b _).trans (square_atom_large e))
  have bad : pr (fun w : X → Fin T => ∃ p, g p w) ≤ 15/16 := by
    apply le_trans _ (show (7:ℝ)/8+1/64 ≤ 15/16 by norm_num)
    apply le_trans _ (add_le_add small large)
    apply le_trans _ (pr_or _ _)
    apply pr_mono
    rintro w ⟨p,hp⟩
    rcases le_or_gt p.val T with e|e
    · exact Or.inl ⟨p,e,hp⟩
    have ne : V p ≠ ⊤ := by
      intro eq
      have u := hp.1
      rw [eq,finrank_top,finrank_pi] at u
      omega
    exact Or.inr ⟨p,covers p ne,e,hp⟩
  apply pr_good bad
  intro w good
  let C := column_single w
  refine ⟨fun i _ => box_entry_bound w i,?_⟩
  intro p h
  apply lt_of_le_not_ge le_sup_left
  intro sub
  have u : rspace (PF p) Cᵀ ≤ V p := le_sup_right.trans sub
  exact good ⟨p,h,u (row_in _ Cᵀ ())⟩

lemma select_single (V : Spaces X) (ht : 65536 ≤ T) (S : Finset Nat.Primes)
    (list : 64*S.card ≤ T) (covers : ∀ p, V p ≠ ⊤ → p ∈ S) :
    ∃ C : Matrix X Unit ℤ, (∀ i j, |C i j| ≤ T) ∧
      ∀ p, finrank (PF p) (V p)+2 ≤ Fintype.card X → V p < V p ⊔ rspace (PF p) Cᵀ := by
  obtain ⟨w,bd,h⟩ := pr_exists_pos (lt_of_lt_of_le (by norm_num)
    (single_frequency V ht S list covers))
  exact ⟨column_single w,bd,h⟩

/-- Each of the first d columns improves every deficiency of at least
two. A final pair deals with the remaining deficiencies of one. -/
theorem cover_columns (V : Spaces X) (ht : 65536 ≤ T) (S : Finset Nat.Primes)
    (list : 64*S.card ≤ T) (covers : ∀ p, V p ≠ ⊤ → p ∈ S)
    (d : ℕ) (dim : ∀ p, Fintype.card X ≤ finrank (PF p) (V p) + (d+1)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C : Matrix X Y ℤ),
      Fintype.card Y = d+2 ∧ (∀ i j, |C i j| ≤ T) ∧
      ∀ p, V p ⊔ rspace (PF p) Cᵀ = ⊤ := by
  induction d generalizing V with
  | zero =>
    obtain ⟨C,b,u⟩ := select_pair V ht S list covers
    refine ⟨Bool,inferInstance,inferInstance,C,Fintype.card_bool,b,?_⟩
    intro p
    by_cases e : V p = ⊤
    · rw [e,top_sup_eq]
    apply eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [finrank_pi]
    exact (dim p).trans (finrank_lt_finrank_of_lt (u p e))
  | succ d ih =>
    obtain ⟨C,b,u⟩ := select_single V ht S list covers
    let W : Spaces X := fun p => V p ⊔ rspace (PF p) Cᵀ
    have c (p) (hp : W p ≠ ⊤) : p ∈ S :=
      covers p (fun e => hp (by unfold W; rw [e,top_sup_eq]))
    have m (p) : Fintype.card X ≤ finrank (PF p) (W p) + (d+1) := by
      have s : finrank (PF p) (V p) ≤ finrank (PF p) (W p) := finrank_mono le_sup_left
      by_cases e : finrank (PF p) (V p)+2 ≤ Fintype.card X
      · have l : finrank (PF p) (V p) < finrank (PF p) (W p) :=
          finrank_lt_finrank_of_lt (u p e)
        have := dim p
        omega
      omega
    obtain ⟨Y,_,_,D,sz,bd,full⟩ := ih W c m
    refine ⟨Unit ⊕ Y,inferInstance,inferInstance,wide C D,?_,?_,?_⟩
    · rw [Fintype.card_sum,Fintype.card_unit,sz]; omega
    · rintro i (j|j)
      · exact b i j
      exact bd i j
    intro p
    rw [wide_columns,← sup_assoc]
    exact full p

end
end BD
