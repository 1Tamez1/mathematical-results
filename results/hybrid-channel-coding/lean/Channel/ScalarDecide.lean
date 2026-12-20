import Channel.ScalarOrder

/-! Exhaustive integer test for both scalar problems, with a bound on the search.
No external solver is needed. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar

variable {r n M : ℕ} {exactly : Bool}

def between (a b c : Node r n) : Decidable (Between a b c) := by
  unfold Between Square.Seg
  infer_instance

def listed (a b : Node r n) (D : Fin M → Node r n) :
    Decidable (∃ j, Between a b (D j)) := by
  letI : DecidablePred (fun j => Between a b (D j)) := fun j => between a b (D j)
  infer_instance

def forOne (exactly : Bool) (f : Node r n → Fin (count r n)) (M : ℕ) (w : Node r n) :
    Decidable (
    (∃ D : Fin M → Node r n, ∀ a b, f a ≤ f w → f w ≤ f b →
      (exactly = true ∨ a = b) → ∃ j, Between a b (D j)) ∧
    ∃ D : Fin M → Node r n, ∀ a b, f a ≤ f w → f w < f b → ∃ j, Between a b (D j)) := by
  letI di : DecidablePred (fun D : Fin M → Node r n =>
      ∀ a b, f a ≤ f w → f w ≤ f b →
        (exactly = true ∨ a = b) → ∃ j, Between a b (D j)) := fun D => by
    letI de (a b : Node r n) : Decidable (∃ j, Between a b (D j)) := listed a b D
    infer_instance
  letI dj : DecidablePred (fun D : Fin M → Node r n =>
      ∀ a b, f a ≤ f w → f w < f b → ∃ j, Between a b (D j)) := fun D => by
    letI de (a b : Node r n) : Decidable (∃ j, Between a b (D j)) := listed a b D
    infer_instance
  infer_instance

def tables (exactly : Bool) (f : Node r n → Fin (count r n)) (M : ℕ) :
    Decidable (Tests exactly f M) := by
  letI dx (w : Node r n) := forOne exactly f M w
  unfold Tests
  infer_instance

def search (exactly : Bool) (r n M : ℕ) : Decidable (Check exactly r n M) := by
  letI : DecidablePred (fun f : Node r n → Fin (count r n) => Tests exactly f M) :=
    fun f => tables exactly f M
  unfold Check
  infer_instance

def accepts (exactly : Bool) (r n M : ℕ) : Bool :=
  @decide _ (search exactly r n M)

theorem accepts_iff : accepts exactly r n M = true ↔ Plan exactly r n M :=
  (@decide_eq_true_iff _ (search exactly r n M)).trans check_iff

lemma feasible (exactly : Bool) (r n : ℕ) : Check exactly r n (count r n) := by
  let e := Fintype.equivFinOfCardEq (size r n)
  have z (a b) : ∃ j, Between a b (e.symm j) := by
    refine ⟨e a,?_⟩
    rw [e.symm_apply_apply]
    intro i
    rcases le_total (a i) (b i) with h|h
    · exact Or.inl ⟨le_rfl,h⟩
    exact Or.inr ⟨h,le_rfl⟩
  exact ⟨e,fun _ => ⟨⟨e.symm,fun a b _ _ _ => z a b⟩,e.symm,fun a b _ _ => z a b⟩⟩

lemma exists_test (exactly : Bool) (r n : ℕ) : ∃ M, Check exactly r n M :=
  ⟨_,feasible exactly r n⟩

def optimum (exactly : Bool) (r n : ℕ) :=
  letI : DecidablePred (fun M => Check exactly r n M) := fun M => search exactly r n M
  Nat.find (exists_test exactly r n)

theorem result (exactly : Bool) (r n : ℕ) :
    let N := optimum exactly r n
    Plan exactly r n N ∧ 0 < N ∧ N ≤ count r n ∧ ∀ M, Plan exactly r n M → N ≤ M := by
  letI : DecidablePred (fun M => Check exactly r n M) := fun M => search exactly r n M
  have a := exists_test exactly r n
  have q := check_iff.mp (Nat.find_spec a)
  exact ⟨q,q.positive,Nat.find_min' a (feasible exactly r n),
    fun _ g => Nat.find_min' a (check_iff.mpr g)⟩

end Channel.ScalarPlan
