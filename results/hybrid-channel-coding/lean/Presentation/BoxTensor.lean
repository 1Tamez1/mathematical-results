import Presentation.BoxProductRule

/-! Product of two families of mesh projections and homotopies.
The two terms have different bidegrees, so union represents addition. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {Z : Type*} {S : Cells Y} {T : Cells Z}
variable {P H : ℕ → Y → Finset Y} {Q K : ℕ → Z → Finset Z}
variable {M A : Y → Finset Y} {N B : Z → Finset Z}
variable {k l d e : ℕ}

def stack (P : ℕ → Y → Finset Y) (Q : ℕ → Z → Finset Z) (i : ℕ) :=
  cross (P i) (Q i)

def sweepPair (P H : ℕ → Y → Finset Y) (Q K : ℕ → Z → Finset Z) (i : ℕ) (u : Y × Z) :=
  cross (H i) (Q (i-1)) u ∪ cross (P i) (K i) u

lemma Steps.stack (p : Steps S P H) (q : Steps T Q K) :
    Steps (S.prod T) (Mesh.stack P Q) (sweepPair P H Q K) := by
  constructor
  · rintro i ⟨y,z⟩ ⟨c,d⟩ m
    obtain ⟨a,b⟩ := mem_product.mp m
    change S.dim c + T.dim d = S.dim y + T.dim z
    rw [p.same a,q.same b]
  rintro i ⟨y,z⟩ ⟨c,d⟩ m
  change S.dim c + T.dim d + 1 = S.dim y + T.dim z
  rcases mem_union.mp m with h|h
  · obtain ⟨a,b⟩ := mem_product.mp h
    rw [← p.one a,q.same b,add_right_comm]
  obtain ⟨a,b⟩ := mem_product.mp h
  rw [p.same a,← q.one b,add_assoc]

lemma split_sweep (p : Steps S P H) (Q K : ℕ → Z → Finset Z) (i : ℕ)
    (u : Y × Z) (f : Y × Z → Bit) :
    act (sweepPair P H Q K i) f u =
      act (cross (H i) (Q (i-1))) f u + act (cross (P i) (K i)) f u := by
  apply sum_union
  rw [disjoint_left]
  intro z a b
  have v := p.one (mem_product.mp a).1
  have w := p.same (mem_product.mp b).1
  omega

lemma sweep_rule (p : Steps S P H) (T : Cells Z) (Q K : ℕ → Z → Finset Z) (i : ℕ)
    (u : Y × Z) (f : Y × Z → Bit) :
    difference (S.prod T) (sweepPair P H Q K i) f u =
      difference (S.prod T) (cross (H i) (Q (i-1))) f u +
      difference (S.prod T) (cross (P i) (K i)) f u := by
  have e : act (sweepPair P H Q K i) f =
      act (cross (H i) (Q (i-1))) f + act (cross (P i) (K i)) f :=
    funext fun v => split_sweep p Q K i v f
  simp only [difference,e,split_sweep p]
  simp only [act,Pi.add_apply,sum_add_distrib]
  ac_rfl

theorem Motion.stack (p : Motion S P H) (q : Motion T Q K) (e : Steps S P H) :
    Motion (S.prod T) (Mesh.stack P Q) (sweepPair P H Q K) := by
  constructor
  · rintro ⟨a,b⟩
    simp [Mesh.stack,cross,p.start,q.start]
  · intro y
    simp [sweepPair,cross,p.first,q.first]
  · intro i f y
    have w := prod_commute p q i i f y
    unfold difference at w
    exact (eq_neg_of_add_eq_zero_left w).trans (ZMod.neg_eq_self_mod_two _)
  intro i f y
  change difference _ _ _ _ = _
  rw [sweep_rule e, Nat.add_sub_cancel, prod_start p q,prod_end p q]
  unfold Mesh.stack
  rw [add_assoc,← add_assoc (act (cross (P (i+1)) (Q i)) f y),cancel,zero_add]

end
end Presentation.Mesh
