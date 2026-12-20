import Proof.Independent
import Proof.ShortSupport

/-! The prefix tests with the original independent-entry distribution.
The field and the tested subspace can be functions of all revealed data. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

lemma Law.subsets {Ω : Type} [Fintype Ω] (μ : Law Ω) {n : ℕ}
    {g : Finset (Fin n) → Ω → Prop} (k : ℕ) {a : ℝ}
    (b : ∀ s, s.card = k → μ.prob (g s) ≤ a) :
    μ.prob (fun w => ∃ s, s.card = k ∧ g s w) ≤ (n.choose k : ℝ) * a := by
  let S := (univ : Finset (Fin n)).powersetCard k
  have hc : S.card = n.choose k := by simp [S]
  rw [← hc]
  exact μ.union_le S g (by
    rintro w ⟨s,e,hw⟩
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,e⟩,hw⟩)
    (fun s hs => b s (mem_powersetCard.mp hs).2)

namespace Flip
abbrev Mask (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := Fin n → Mask n

variable {n m l L a : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℤ} (r : Rate)

def model (r : Rate) (n : ℕ) := ((coin r).iid (Fin n)).iid (Fin n)
def line (A : Matrix (Fin n) (Fin n) ℤ) := fun i => trial (A i)

lemma conditional_tests (b : Binary A)
    (Q : Fin n → Table n → Test n) (s : Finset (Fin n))
    (seen : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ∀ w x, Q i (Function.update w j x) = Q i w) :
    (model r n).prob (fun w => ∀ i ∈ s, (Q i w).hit m l (line A i (w i))) ≤
      (allowance r l m)^s.card := by
  apply Law.many _ (fun i w => (Q i w).hit m l (line A i (w i))) s (allowance_nn r _ _)
  · intro i hi j hj lt w x hx
    rwa [seen i hi j hj lt.le,Function.update_of_ne lt.ne] at hx
  intro i hi w
  simp only [seen i hi i hi le_rfl w,Function.update_self]
  by_cases hv : Spread (Q i w).V m l
  · have u := affine r (A i) (b i) (Q i w).V 0 hv
    simpa [Test.hit,hv,line] using u
  rw [Law.zero_prob _ (fun _ x => hv x.1)]
  exact allowance_nn r l m

lemma short_probability (b : Binary A) (P S R : Finset (Fin n)) (k : slots n) :
    (model r n).prob (shortEvent (line A) P S R k) ≤ (allowance r 1 S.card)^(P \ R).card := by
  apply conditional_tests r b (fun _ w => shortTest (draw A w) S R k) (P \ R)
  intro _ _ j hj _ w x
  apply shortTest_congr
  intro i hi
  exact sample_unchanged (line A) _ (by rintro rfl; exact (mem_sdiff.mp hj).2 hi) _

lemma allowance_le_one (l d : ℕ) : allowance r l d ≤ 1 := by
  have h : (1-r.a)^d ≤ 1 :=
    pow_le_one₀ (by linarith [r.half]) (by linarith [r.pos])
  unfold allowance
  have := mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (n:=l)))
  linarith

lemma slice_cost (b : Binary A) (P : Finset (Fin n)) (s v q : ℕ)
    (k : slots n) (hq : q+v ≤ P.card) :
    (model r n).prob (shortSlice (line A) P s v k) ≤
      (n.choose s : ℝ) * ((n.choose v : ℝ) * (allowance r 1 s)^q) := by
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
  exact pow_le_pow_of_le_one (allowance_nn r _ _) (allowance_le_one r _ _) ord

theorem unseen_bound (b : Binary A) (P : Finset (Fin n)) (hl : 0 < L)
    (hm : m ≤ n) {q : ℕ} (hq : q+m ≤ P.card) {u : ℝ} (hu : 0 ≤ u)
    (cost : ∀ s v : ℕ, L ≤ s → s < m → v ≤ s →
      (n.choose s : ℝ) * ((n.choose v : ℝ) * (allowance r 1 s)^q) ≤ u) :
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

theorem repeated_bound (b : Binary A) (hm : m+l ≤ n/2) (hl : 0 < l) (L a : ℕ) :
    (model r n).prob (fun w => Regular (draw A w) (Iio (halfway n)) m L ∧ (draw A w).det ≠ 0 ∧
      ¬ deficiency (draw A w) (l+L+a)) ≤
      (n:ℝ) * ((n*n+1 : ℝ) * ((n.choose a : ℝ) * (allowance r l m)^a)) := by
  let μ := model r n
  apply le_trans (b:=μ.prob (fun w => ∃ (i : Fin n) (k : slots n) (s : Finset (Fin n)),
    s.card = a ∧ repeats (line A) m l i k s w))
  · exact μ.prob_mono fun w hb => repeated_capture hm hl w (binary b w) hb.1 hb.2.1 hb.2.2
  apply le_trans (μ.index (a:=((n*n+1 : ℝ) * ((n.choose a : ℝ) * (allowance r l m)^a))) ?_)
    (by rw [Fintype.card_fin])
  intro i
  apply le_trans (μ.index (a:=((n.choose a : ℝ) * (allowance r l m)^a)) ?_)
    (by simp [slots])
  intro k
  apply Law.subsets
  intro s sz
  rw [←sz]
  by_cases u : ∀ j ∈ s, i < j
  · apply le_trans _ (conditional_tests r b (l:=l) (m:=m) (nextTest (line A) i k) s
      (fun j hj _ _ le => nextTest_seen (u j hj) le))
    exact μ.prob_mono fun _ hw => hw.2
  rw [μ.zero_prob (fun _ hw => u hw.1)]
  exact pow_nonneg (allowance_nn r _ _) _

end Flip
end
end BD
