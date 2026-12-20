import Presentation.BoxTensor

/-! Tensorization of the row-support bounds for the two operators.
These are counts of possible fine input faces per output face. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {Z : Type*} {S : Cells Y} {T : Cells Z}
variable {P H : ℕ → Y → Finset Y} {Q K : ℕ → Z → Finset Z}
variable {M A : Y → Finset Y} {N B : Z → Finset Z}
variable {k l d e : ℕ}

variable {R : ℕ → ℕ}

structure Rows (S : Cells Y) (P H : ℕ → Y → Finset Y) (R : ℕ → ℕ) (k : ℕ) :
    Prop extends Steps S P H where
  depth : Depth S k
  basic : ∀ i y, (P i y).card ≤ R i ^ (k-S.dim y)
  swept : ∀ i y, (H i y).card ≤ k * R i ^ (k+1-S.dim y)

lemma Rows.mesh (h : Rows S P H R k) (p : Monotone R) :
    MeshSize S P H (fun i => (R i : ℝ)) k := by
  refine ⟨h.toSteps,?_,?_⟩
  · intro y
    have v := h.basic (S.dim y) y
    exact_mod_cast v.trans (Nat.pow_le_pow_left (p (Nat.le_succ _)) _)
  intro y _
  exact_mod_cast h.swept (S.dim y) y

lemma solve_product (a : d ≤ k) (b : e ≤ l) (r : ℕ) :
    r^(k-d) * r^(l-e) = r^(k+l-(d+e)) := by
  rw [← pow_add,show k-d+(l-e)=k+l-(d+e) by omega]

lemma Rows.pair (p : Rows S P H R k) (q : Rows T Q K R l)
    (j : Monotone R) :
    Rows (S.prod T) (stack P Q) (sweepPair P H Q K) R (k+l) := by
  refine ⟨p.toSteps.stack q.toSteps,p.depth.prod q.depth,?_,?_⟩
  · rintro i ⟨y,z⟩
    change (P i y ×ˢ Q i z).card ≤ (R i)^(k+l-(S.dim y+T.dim z))
    rw [card_product]
    exact (Nat.mul_le_mul (p.basic i y) (q.basic i z)).trans_eq
      (solve_product (p.depth y) (q.depth z) _)
  rintro i ⟨y,z⟩
  have a := p.depth y
  have b := q.depth z
  have q' : (Q (i-1) z).card ≤ (R i)^(l-T.dim z) :=
    (q.basic (i-1) z).trans (Nat.pow_le_pow_left (j (Nat.sub_le _ _)) _)
  refine (card_union_le _ _).trans ?_
  simp only [cross,card_product]
  change (H i y).card * (Q (i-1) z).card + (P i y).card * (K i z).card ≤
    (k+l) * R i ^ (k+l+1-(S.dim y+T.dim z))
  rw [add_mul]
  refine Nat.add_le_add ((Nat.mul_le_mul (p.swept i y) q').trans ?_)
    ((Nat.mul_le_mul (p.basic i y) (q.swept i z)).trans ?_)
  · rw [mul_assoc,← pow_add,show k+1-S.dim y+(l-T.dim z)=k+l+1-(S.dim y+T.dim z)
        by omega]
  rw [mul_left_comm,← pow_add,show k-S.dim y+(l+1-T.dim z)=k+l+1-(S.dim y+T.dim z)
      by omega]

end
end Presentation.Mesh
