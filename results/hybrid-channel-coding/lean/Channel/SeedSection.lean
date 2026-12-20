import Channel.Coupled
import Channel.NullCode

/-! With a public real seed the set of failing seeds for a single
input can be non-Borel even for one noisy scalar. All deterministic
members can have Borel failure sets and all inputs can have risk zero. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {r k M : ℕ} {ε δ L : ℝ} {a : Vec r → Fin M} {G : Fin M → Vec r}
    {T : Set (ℝ × ℝ)}

open Failure

def rule (j : Fin k) (l : 0 ≤ L) (a : Vec r → Fin M) (G : Fin M → Vec r)
    (T : Set (ℝ × ℝ)) (y : ℝ) : RealCode r k M L where
  analog _ := 0
  bounded _ := fun _ => ⟨le_rfl,zero_le_one⟩
  lip := fun _ _ v _ => Within.self _ (mul_nonneg l v)
  digital := a
  decode i z := if (y,z j) ∈ T then 1 else G i

lemma rule_joint (j : Fin k) (l : 0 ≤ L) (b : Measurable a) (G : Fin M → Vec r)
    (u : MeasurableSet T) : Joint (rule j l a G T) := by
  refine ⟨measurable_const,b.comp measurable_snd,?_⟩
  have E : MeasurableSet {z : ℝ × Fin M × Vec k | (z.1,z.2.2 j) ∈ T} :=
    (measurable_fst.prodMk ((measurable_pi_apply j).comp
      (measurable_snd.comp measurable_snd))) u
  exact (measurable_const (a:=(1:Vec r))).ite E
    ((measurable_of_finite G).comp (measurable_fst.comp measurable_snd))

lemma rule_bound (j : Fin k) (l : 0 ≤ L) (T : Set (ℝ × ℝ))
    (g : ∀ x, Cube x → Within ε x (G (a x))) (x : Vec r) (v : Cube x) :
    {y | ¬ (rule j l a G T y).Good ε δ x} ⊆ Prod.fst '' T := by
  intro y u
  change ¬∀ z, Within δ (0:Vec k) z → Within ε x
    (if (y,z j) ∈ T then 1 else G (a x)) at u
  push_neg at u
  obtain ⟨z,_,o⟩ := u
  by_cases w : (y,z j) ∈ T
  · exact ⟨_,w,rfl⟩
  rw [if_neg w] at o
  exact (o (g x v)).elim

lemma seed_section (j : Fin k) (l : 0 ≤ L) (p : 0 < r) (e : ε < 1)
    (g : ∀ x, Cube x → Within ε x (G (a x))) (b : ∀ z ∈ T, z.2 ∈ Icc 0 δ) :
    {y | ¬ (rule j l a G T y).Good ε δ (0:Vec r)} = Prod.fst '' T := by
  refine Subset.antisymm (rule_bound j l T g _ (fun _ => ⟨le_rfl,zero_le_one⟩)) ?_
  rintro _ ⟨⟨y,z⟩,h,rfl⟩
  obtain ⟨u,v⟩ := b _ h
  change 0 ≤ z at u
  change z ≤ δ at v
  have w : Within δ (0:Vec k) (fun _ => z) := fun _ =>
    ⟨add_nonneg u (u.trans v),by simpa using v⟩
  intro f
  have m := (f _ w (first p)).2
  change (if (y,z) ∈ T then (1:Vec r) else G _) (first p) ≤ 0+ε at m
  rw [if_pos h,Pi.one_apply,zero_add] at m
  exact e.not_ge m

theorem bad_section (p : 0 < r) (k' : 0 < k) (l : 0 ≤ L) (u : 0 < ε) (e : ε < 1)
    (d : 0 < δ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∃ (F : ℝ → Code r k (Digital.count r ε) L) (x : X r),
      Coupled F ∧ Pointwise F ρ ε δ 0 ∧
      (∀ y, MeasurableSet ((F y).misses ε δ)) ∧
      ¬ MeasurableSet {y | ¬ Good (F y) ε δ x} ∧
      ¬ MeasurableSet {z : X r × ℝ | ¬ Good (F z.2) ε δ z.1} := by
  obtain ⟨T,B,m,c,z,b,s,v⟩ := null_rectangle zero_lt_one d ρ
  obtain ⟨a,G,w,j⟩ := Digital.labels r u
  let R := Query.clip ∘ G
  have J (x : Vec r) (v : Cube x) : Within ε x (R (a x)) :=
    (within_dist u.le).mpr ((Query.clip_near v _).trans ((min_le_right _ _).trans
      ((within_dist u.le).mp (j x v))))
  let A := rule (first k') l a R T
  have g : Joint A := rule_joint _ _ w R m
  have t (y : ℝ) (i : Fin _) (w : Vec k) : Cube ((A y).decode i w) := by
    change Cube (if (y,w (first k')) ∈ T then (1:Vec r) else R i)
    split
    · exact fun _ => ⟨zero_le_one,le_rfl⟩
    exact Query.clip_cube _
  let F y := inside (A y) (g.legal _) l
  have eq (y : ℝ) (x : X r) : Good (F y) ε δ x ↔ (A y).Good ε δ x.val :=
    inside_exact _ _ u.le d.le (t y) x
  let x : X r := ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have n : ¬ MeasurableSet {y | ¬ Good (F y) ε δ x} := by
    intro N
    simp only [eq] at N
    rw [← seed_section (first k') l p e J (fun z h => (b z h).2)] at v
    exact v N
  refine ⟨F,x,coupled_inside g l,?_,?_,n,fun h => n (measurable_prodMk_left h)⟩
  · intro w
    have H : {y | ¬Good (F y) ε δ w} ⊆ B := by
      intro y h
      exact s (rule_bound (first k') l T J _ w.property
        (show y ∈ _ from fun j => h ((eq y w).mpr j)))
    rw [Measure.real,measure_mono_null H z,ENNReal.toReal_zero]
  intro y
  let S := {z : Vec k | (y,z (first k')) ∈ T}
  by_cases q : ∃ z ∈ S, Within δ (0:Vec k) z
  · obtain ⟨z,h,t⟩ := q
    have K : (F y).misses ε δ = {x : X r | ε < dist x.val (1:Vec r)} := by
      ext w
      simp only [Code.misses,mem_setOf,eq]
      constructor
      · intro H
        by_contra! a'
        apply H
        intro z' _
        change Within ε w.val (if (y,z' (first k')) ∈ T then 1 else R (a w.val))
        split
        · exact (within_dist u.le).mpr a'
        exact J _ w.property
      intro H v'
      have f := v' _ t
      change Within ε w.val (if (y,z (first k')) ∈ T then 1 else R (a w.val)) at f
      rw [if_pos (show (y,z (first k')) ∈ T from h)] at f
      exact H.not_ge ((within_dist u.le).mp f)
    rw [K]
    exact measurableSet_lt measurable_const (measurable_subtype_coe.dist measurable_const)
  have K : (F y).misses ε δ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w h
    apply h
    apply (eq y w).mpr
    intro z t
    change Within ε w.val (if (y,z (first k')) ∈ T then 1 else R (a w.val))
    rw [if_neg (show (y,z (first k')) ∉ T from fun b => q ⟨z,b,t⟩)]
    exact J _ w.property
  rw [K]
  exact MeasurableSet.empty

end
end Channel.Domain
