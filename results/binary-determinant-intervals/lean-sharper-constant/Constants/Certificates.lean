import Proof.FlipConclusion
import Proof.OneNormal

/-! A sharper one-axis estimate and a second pass over supports.
The second pass preserves codimension, even when a rational witness
could be used in the original first-pass test. -/
namespace BD.Optim
open Real Finset Matrix Module Submodule Presentation.DetRange Flip
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n m L l a : ℕ} [NeZero n] {A : Square n} (r : Rate)

def single (s : ℕ) := (1+(1-2*r.a)^s)/2

lemma single_nn (s : ℕ) : 0 ≤ single r s := by
  unfold single
  have := pow_nonneg (sub_nonneg.mpr r.half) s
  linarith

lemma single_one (s : ℕ) : single r s ≤ 1 := by
  have := pow_le_one₀ (sub_nonneg.mpr r.half) (show 1-2*r.a ≤ 1 by linarith [r.pos]) (n:=s)
  unfold single
  linarith

lemma short_probability (b : Binary A) (P S R : Finset (Fin n)) (k : slots n) :
    (model r n).prob (shortEvent (line A) P S R k) ≤ (single r S.card)^(P \ R).card := by
  let Q := fun w => shortTest (draw A w) S R k
  have seen (i) (hi : i ∈ P \ R) (w : Table n) x : Q (Function.update w i x) = Q w := by
    apply shortTest_congr
    intro j hj
    exact sample_unchanged (line A) w (by rintro rfl; exact (mem_sdiff.mp hi).2 hj) _
  apply Law.many _ (fun i w => (Q w).hit S.card 1 (line A i (w i))) (P \ R) (single_nn r _)
  · intro i _ j hj lt w x hx
    rwa [seen j hj,Function.update_of_ne lt.ne] at hx
  intro i hi w
  simp only [seen i hi,Function.update_self]
  by_cases hv : Spread (Q w).V S.card 1
  · have u := conditional_bound r (singleAllowance r)
      (by intro l; unfold singleAllowance; split <;> norm_num)
      (by intro d; simp [singleAllowance]) (Flip.single_step r)
      (A i) (b i) (Q w).V 0 ∅ (d:=S.card) (by simp) hv
    simpa [Test.hit,hv,line,trial,singleAllowance,single] using u
  rw [Law.zero_prob _ (fun _ x => hv x.1)]
  exact single_nn _ _

lemma slice_cost (b : Binary A) (P : Finset (Fin n)) (s v q : ℕ)
    (k : slots n) (hq : q+v ≤ P.card) :
    (model r n).prob (shortSlice (line A) P s v k) ≤
      (n.choose s : ℝ) * ((n.choose v : ℝ) * (single r s)^q) := by
  unfold shortSlice
  apply Law.subsets
  intro S hS
  apply Law.subsets
  intro R hR
  apply (short_probability r b P S R k).trans
  rw [hS]
  have ord : q ≤ (P \ R).card := by
    have := card_sdiff_add_card_inter P R
    have := card_le_card (inter_subset_right (s₁:=P) (s₂:=R))
    omega
  exact pow_le_pow_of_le_one (single_nn r _) (single_one r _) ord

theorem unseen_bound (b : Binary A) (P : Finset (Fin n)) (hl : 0 < L)
    (hm : m ≤ n) {q : ℕ} (hq : q+m ≤ P.card) {u : ℝ} (hu : 0 ≤ u)
    (cost : ∀ s v : ℕ, L ≤ s → s < m → v ≤ s →
      (n.choose s : ℝ) * ((n.choose v : ℝ) * (single r s)^q) ≤ u) :
    (model r n).prob (fun w => unseen (draw A w) P m L) ≤
      (n:ℝ) * (n * ((n*n+1 : ℝ) * u)) := by
  let μ := model r n
  let event (s v : ℕ) (k : slots n) (w : Table n) :=
    L ≤ s ∧ s < m ∧ v ≤ s ∧ shortSlice (line A) P s v k w
  apply le_trans (b:=μ.prob (fun w => ∃ s ∈ range n, ∃ v ∈ range n, ∃ k, event s v k w))
  · apply μ.prob_mono
    intro w bad
    obtain ⟨S,hs,ls,R,hr,k,e⟩ := hidden_capture (f:=line A) (m:=m) P hl w (binary b w) bad
    exact ⟨S.card,mem_range.mpr (by omega),R.card,mem_range.mpr (by omega),k,hs,ls,hr,
      S,rfl,R,rfl,e⟩
  have line1 : ((range n).card : ℝ) = n := by simp
  have line2 : (Fintype.card (slots n) : ℝ) = n*n+1 := by simp [slots]
  apply le_trans (μ.union_le _ _ (fun _ hw => hw) (a:=((n:ℝ)*((n*n+1:ℝ)*u))) ?_) (by rw [line1])
  intro s _
  apply le_trans (μ.union_le _ _ (fun _ hw => hw) (a:=((n*n+1:ℝ)*u)) ?_) (by rw [line1])
  intro v _
  apply le_trans (μ.index (a:=u) ?_) (by rw [line2])
  intro k
  by_cases ok : L ≤ s ∧ s < m ∧ v ≤ s
  · obtain ⟨ls,sm,vs⟩ := ok
    apply le_trans _ (cost s v ls sm vs)
    exact (μ.prob_mono (fun _ h => h.2.2.2)).trans (slice_cost r b P s v q k (by omega))
  rw [μ.zero_prob (fun _ e => ok ⟨e.1,e.2.1,e.2.2.1⟩)]
  exact hu

/-- A rank bound survives the choice of detector. We may pad the
exposed set to exactly s rows before forming the list. -/
lemma rank_certificate {S P : Finset (Fin n)} (b : Binary A) (hp : S.card ≤ P.card)
    (p : Place) (loss : finrank (FieldAt p) (screen (FieldAt p) A S P) + L ≤ n) (hl : 0 < L) :
    ∃ R ⊆ P, R.card = S.card ∧ ∃ q ∈ Set.range (candidates (bag A S R)),
      finrank (FieldAt q) (screen (FieldAt q) A S P) + L ≤ n ∧
      screen (FieldAt q) A S R = screen (FieldAt q) A S P := by
  let K := FieldAt p
  change finrank K (screen K A S P) + L ≤ n at loss
  obtain ⟨R,hr,eq,sz⟩ := pivots (axes K Sᶜ) A P
  have size : R.card + L ≤ S.card := by
    rw [axes_rank,card_compl,Fintype.card_fin] at sz
    unfold screen at loss
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  have full : screen K A S R = screen K A S P := eq
  have extend (T : Finset (Fin n)) (sub : R ⊆ T) (le : T ⊆ P) :
      screen K A S T = screen K A S P :=
    le_antisymm (screen_mono le) (full.ge.trans (screen_mono sub))
  by_cases e : finrank ℚ (screen ℚ A S P) + L ≤ n
  · obtain ⟨U,hu,hv,hs⟩ := pivots (axes ℚ Sᶜ) A P
    rw [axes_rank,card_compl,Fintype.card_fin] at hs
    have cnt := card_le_univ S
    rw [Fintype.card_fin] at cnt
    have small : U.card ≤ S.card := by unfold screen at e; omega
    obtain ⟨T,ut,tp,ct⟩ := exists_subsuperset_card_eq hu small hp
    refine ⟨T,tp,ct,none,candidate_zero _,e,le_antisymm (screen_mono tp) ?_⟩
    exact hv.ge.trans (screen_mono ut)
  have gap : finrank K (screen K A S R) < finrank ℚ (screen ℚ A S P) := by
    rw [full]; omega
  have find : ∃ T ⊆ P, R ⊆ T ∧ T.card ≤ S.card ∧
      finrank K (screen K A S P) < finrank ℚ (screen ℚ A S T) := by
    by_cases g : finrank K (screen K A S P) < finrank ℚ (screen ℚ A S R)
    · exact ⟨R,hr,Subset.rfl,by omega,g⟩
    obtain ⟨i,hi,vis⟩ := one_more ℚ hr
      (show finrank ℚ (screen ℚ A S R) < finrank ℚ (screen ℚ A S P) by
        rw [full] at gap; omega)
    refine ⟨insert i R,insert_subset hi hr,subset_insert _ _,(card_insert_le _ _).trans (by omega),?_⟩
    rw [screen_insert,rank_grow vis,← full]
    have w := rank_lift (K:=K) id (bag A S R) (bits_bag b)
    rw [rows_bag,rows_bag] at w
    exact Nat.lt_succ_of_le w
  obtain ⟨T,tp,rt,ct,drop⟩ := find
  obtain ⟨U,tu,up,cu⟩ := exists_subsuperset_card_eq tp ct hp
  have eqU := extend U (rt.trans tu) up
  have dropU : finrank K (screen K A S U) < finrank ℚ (screen ℚ A S U) := by
    rw [eqU]
    exact drop.trans_le (finrank_mono (screen_mono tu))
  refine ⟨U,up,cu,p,?_,loss,eqU⟩
  cases p with
  | none => exact candidate_zero _
  | some p =>
    apply candidate_drop _ _ (bits_bag b)
    rw [rows_bag,rows_bag]
    exact dropU

end
end BD.Optim
