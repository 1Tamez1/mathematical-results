import Channel.WorstReading

/-! For a fixed wire a single finite test works even with exact analog
readings. With no risk and no noise an exact test can be extracted from one fiber. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

open Finset

lemma from_packing (e : 0 ≤ ε) (u : 0 < N)
    (b : ∀ z (U : Finset (X r)), (U:Set (X r)) ⊆ room f δ z → Separated U ε → U.card ≤ N)
    (y : Vec k) : (tables (N*2^(r-1)) (room f δ y) ε).Nonempty := by
  cases r with
  | zero =>
    refine ⟨fun _ => project 0,fun x _ => ⟨⟨0,by positivity⟩,?_⟩⟩
    exact (within_dist e).mp (show Within ε x.val (project (0:Vec 0)).val
      from fun i => Fin.elim0 i)
  | succ r =>
    rw [Nat.succ_sub_one]
    apply finite_tables
    intro U h
    exact half_cover e U (fun P t w => b y P (fun _ z => h (t z)) w)

theorem hard_test (f : X r → X k) (e : 0 < ε) (d : 0 ≤ δ) :
    ∃ (n : ℕ) (v : Fin n → X r) (y : Vec k),
      0 < n ∧ IsProbabilityMeasure (onList v) ∧ (∀ i, v i ∈ room f δ y) ∧
      (∀ i j, dist (v i) (v j) ≤ 2*ε → i = j) ∧
      (∀ L p M, Single f (onList v) L ε δ p M → (1-p)*n ≤ M) ∧
      ∀ L, 0 ≤ L → (∀ x w, dist (f x) (f w) ≤ L*dist x w) →
        Full f L ε δ (n*2^(r-1)*shades k δ) := by
  obtain ⟨y,P,u,h,t,a⟩ := maximal f e d
  let z := (Fintype.equivFin P).symm
  let v (i) := (z i).val
  have b : 0 < Fintype.card P := by simpa using u
  have g (i) : v i ∈ room f δ y := h (z i).property
  have s (i j) (w : dist (v i) (v j) ≤ 2*ε) : i = j :=
    z.injective (Subtype.ext (t _ (z i).property _ (z j).property w))
  refine ⟨_,v,y,b,Query.prob_map (coins_prob b) (show Measurable v from Measurable.of_discrete),
    g,s,fun _ _ _ c => c.pack b g s,fun L l w => ?_⟩
  rw [Fintype.card_coe]
  exact tables_full l e.le d w (by positivity) (from_packing e.le u a)

lemma tables_grow {S : Set (X r)} (b : (tables M S ε).Nonempty) (h : M ≤ J) :
    (tables J S ε).Nonempty := by
  obtain ⟨g,w⟩ := b
  let t (i : Fin M) := i.castLE h
  have a : Function.Injective t := fun _ _ e => Fin.ext (congrArg (fun z : Fin J => z.val) e)
  refine ⟨Function.extend t g (fun _ => project 0),fun x hx => ?_⟩
  obtain ⟨i,u⟩ := w _ hx
  exact ⟨t i,by rw [a.extend_apply]; exact u⟩

lemma zero_failure (l : 0 ≤ L) (e : 0 ≤ ε)
    (s : ∀ x w, dist (f x) (f w) ≤ L*dist x w) (g : ¬ Full f L ε 0 M) :
    ∃ (y : Vec k) (U : Finset (X r)), U.Nonempty ∧ (U:Set (X r)) ⊆ room f 0 y ∧
      ¬ (tables M (U:Set (X r)) ε).Nonempty := by
  by_contra! h
  apply g
  have w (y : Vec k) : (tables M (room f 0 y) ε).Nonempty := by
    refine finite_tables _ (fun U t => ?_)
    rcases U.eq_empty_or_nonempty with z|z
    · subst U
      exact ⟨fun _ => project 0,by simp [tables]⟩
    exact h y U z t
  let x := project (0:Vec r)
  obtain ⟨T,b⟩ := w (f x).val
  obtain ⟨i,_⟩ := b x (dist_self _).le
  exact (signal_criterion l e s i.pos).mpr w

theorem exact_test (l : 0 ≤ L) (e : 0 < ε)
    (s : ∀ x w, dist (f x) (f w) ≤ L*dist x w) :
    ∃ (n : ℕ) (v : Fin n → X r) (y : Vec k),
      0 < n ∧ IsProbabilityMeasure (onList v) ∧ Function.Injective v ∧
      (∀ i, (f (v i)).val = y) ∧ ∀ M, Single f (onList v) L ε 0 0 M ↔ Full f L ε 0 M := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := hard_test f e le_rfl
  let m := minimum (Full f L ε 0)
  have w : Full f L ε 0 m := min_spec ⟨_,a L l s⟩
  have b := (w.laws (le_refl 0)).lists.pos
  have g : ¬ Full f L ε 0 (m-1) := by
    intro h
    have q : m ≤ m-1 := min_le_code h
    omega
  obtain ⟨y,U,u,d,c⟩ := zero_failure l e.le s g
  let z := (Fintype.equivFin U).symm
  let v (i) := (z i).val
  have t : 0 < Fintype.card U := by simpa using card_pos.mpr u
  have i : IsProbabilityMeasure (onList v) :=
    Query.prob_map (coins_prob t) (show Measurable v from Measurable.of_discrete)
  have o (j) : v j ∈ room f 0 y := d (z j).property
  refine ⟨_,v,y,t,i,fun _ _ h => z.injective (Subtype.ext h),
    fun j => dist_le_zero.mp (o j),fun M => ⟨fun h => ?_,fun h => h.laws le_rfl _ i⟩⟩
  have q : m ≤ M := by
    by_contra! p
    obtain ⟨T,hT⟩ := h.each t o
    apply c
    apply tables_grow (M:=M) _ (by omega)
    refine ⟨T,fun x hx => ?_⟩
    simpa only [v,Equiv.apply_symm_apply] using hT (z.symm ⟨x,hx⟩)
  exact (signal_criterion l e.le s (b.trans_le q)).mpr
    (fun y => tables_grow ((signal_criterion l e.le s b).mp w y) q)

end
end Channel.Fixed
