import Constants.Certificates

/-! Amplify the number of visible axes. Expose one *fixed* number
of coordinates and pivot rows. The list position is chosen by a union
bound and all tests see only the exposed rows. -/
namespace BD.Optim
open Real Finset Matrix Module Submodule Presentation.DetRange Flip
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n m L l a s : ℕ} [NeZero n] {A : Square n} (r : Rate)

def secondTest (A : Square n) (P S R : Finset (Fin n)) (k : slots n)
    (m l : ℕ) (w : Table n) :=
  ∀ i ∈ P \ R, (shortTest (draw A w) S R k).hit m l (line A i (w i))

lemma second_bound (b : Binary A) (P S R : Finset (Fin n)) (k : slots n) :
    (model r n).prob (secondTest A P S R k m l) ≤ (allowance r l m)^(P \ R).card := by
  apply Flip.conditional_tests r b (fun _ w => shortTest (draw A w) S R k) (P \ R)
  intro _ _ j hj _ w x
  apply shortTest_congr
  intro i hi
  exact sample_unchanged (line A) _ (by rintro rfl; exact (mem_sdiff.mp hj).2 hi) _

lemma second_capture (b : Binary A) (P : Finset (Fin n)) (hp : s ≤ P.card)
    (hl : 0 < L) (ll : 0 < l) (w : Table n)
    (good : Regular (draw A w) P m L) (bad : ¬ Regular (draw A w) P (s+1) (L+l-1)) :
    ∃ (k : slots n) (S : Finset (Fin n)), S.card = s ∧
      ∃ (R : Finset (Fin n)), R.card = s ∧ secondTest A P S R k m l w := by
  unfold Regular at bad
  push_neg at bad
  obtain ⟨p,V,vp,vr,sz⟩ := bad
  obtain ⟨S,sub,_,cs⟩ := exists_subsuperset_card_eq (subset_univ (outside V))
    (show (outside V).card ≤ s by omega) (hp.trans (card_le_univ P))
  have inV : screen (FieldAt p) (draw A w) S P ≤ V := by
    refine screen_le.mpr ⟨rows_le.mpr ?_,vp⟩
    intro i hi
    rw [vec_pick]
    by_contra no
    exact (mem_compl.mp hi) (sub (mem_outside.mpr no))
  have loss : finrank (FieldAt p) (screen (FieldAt p) (draw A w) S P) + (L+l-1) ≤ n := by
    rw [Fintype.card_fin] at vr
    exact (Nat.add_le_add_right (finrank_mono inV) _).trans vr
  obtain ⟨R,_,szR,q,⟨k,hk⟩,rank,eq⟩ :=
    rank_certificate (binary b w) (cs.le.trans hp) p loss (by omega)
  let u : slots n := Fin.cast (by simp) k
  have hh : shortTest (draw A w) S R u = ⟨q,screen (FieldAt q) (draw A w) S P⟩ := by
    have e : candidates (bag (draw A w) S R) (Fin.cast (by simp) u) = q :=
      (congrArg _ (show Fin.cast (by simp) u = k by ext; rfl)).trans hk
    unfold shortTest
    rw [e]
    simp only [eq]
  refine ⟨u,S,cs,R,szR.trans cs,?_⟩
  intro i hi
  rw [hh]
  change Spread (screen (FieldAt q) (draw A w) S P) m l ∧
    vec (FieldAt q) (draw A w i) ∈ screen (FieldAt q) (draw A w) S P
  refine ⟨?_,screen_rows (mem_rows (mem_sdiff.mp hi).1)⟩
  intro W subW dim
  exact good q W (screen_rows.trans subW) (by rw [Fintype.card_fin]; omega)

theorem bootstrap (b : Binary A) (P : Finset (Fin n)) (hl : 0 < L) (ll : 0 < l)
    {q : ℕ} (hp : q+s ≤ P.card) :
    (model r n).prob (fun w => Regular (draw A w) P m L ∧
        ¬ Regular (draw A w) P (s+1) (L+l-1)) ≤
      (n*n+1 : ℝ) * ((n.choose s : ℝ)*((n.choose s : ℝ)*(allowance r l m)^q)) := by
  let μ := model r n
  apply le_trans (μ.prob_mono (fun w h => second_capture b P (by omega : s ≤ P.card) hl ll w h.1 h.2))
  apply le_trans (μ.index (a:=((n.choose s : ℝ)*((n.choose s : ℝ)*(allowance r l m)^q))) ?_)
    (by simp [slots])
  intro k
  apply Law.subsets
  intro S _
  apply Law.subsets
  intro R sz
  apply (second_bound r b P S R k).trans
  apply pow_le_pow_of_le_one (allowance_nn _ _ _) (allowance_le_one _ _ _)
  have := card_sdiff_add_card_inter P R
  have := card_le_card (inter_subset_right (s₁:=P) (s₂:=R))
  omega

end
end BD.Optim
