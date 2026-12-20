import Proof.Exposure

/-! Probability of a short active set, with the combinatorial and
one-row costs left explicit for the numerical specialization. -/
namespace BD
open Finset Matrix Module
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {m t L : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {f : Fin n → Ω → Fin n → ℤ}

omit [Nonempty Ω] in
lemma pr_index {I : Type} (s : Finset I) {g : I → Ω → Prop} {a : ℝ}
    (b : ∀ i ∈ s, pr (g i) ≤ a) : pr (fun w => ∃ i ∈ s, g i w) ≤ s.card * a :=
  pr_union_le s g (fun _ hw => hw) b

omit [Nonempty Ω] in
lemma pr_all_index {I : Type} [Fintype I] {g : I → Ω → Prop} {a : ℝ}
    (b : ∀ i, pr (g i) ≤ a) : pr (fun w => ∃ i, g i w) ≤ Fintype.card I * a := by
  simpa only [card_univ] using pr_union_le (P:=fun w => ∃ i, g i w) univ g
    (by rintro _ ⟨i,hi⟩; exact ⟨i,mem_univ _,hi⟩) (fun i _ => b i)

omit [NeZero n] [Nonempty Ω] in
lemma pr_powerset {g : Finset (Fin n) → Ω → Prop} (k : ℕ) {a : ℝ}
    (b : ∀ s, s.card = k → pr (g s) ≤ a) :
    pr (fun w => ∃ s, s.card = k ∧ g s w) ≤ (n.choose k : ℝ) * a := by
  let S := (univ : Finset (Fin n)).powersetCard k
  have hc : S.card = n.choose k := by simp [S]
  rw [← hc]
  exact pr_union_le S g (by
    rintro w ⟨s,e,hw⟩
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,e⟩,hw⟩)
    (fun s hs => b s (mem_powersetCard.mp hs).2)

lemma blur_one_le (s n t : ℕ) (u : s ≤ n) : blur n s 1 t ≤ 1 := by
  have h : fade n s ≤ 1 := sub_le_self _ (by positivity)
  have := pow_le_one₀ (fade_nn u) h (n:=t)
  rw [blur,pow_one]
  linarith

def shortSlice (f : Fin n → Ω → Fin n → ℤ) (P : Finset (Fin n))
    (s r : ℕ) (k : slots n) (w : Fin n → Ω) :=
  ∃ S : Finset (Fin n), S.card = s ∧ ∃ R : Finset (Fin n), R.card = r ∧ shortEvent f P S R k w

lemma short_slice_bound (h : Sampler t f A) (P : Finset (Fin n)) (s r q : ℕ)
    (hs : s ≤ n) (hq : q+r ≤ P.card) (k : slots n) :
    pr (shortSlice f P s r k) ≤ (n.choose s : ℝ) * ((n.choose r : ℝ) * (blur n s 1 t)^q) := by
  unfold shortSlice
  apply pr_powerset
  intro S hS
  apply pr_powerset
  intro R hR
  apply (shortEvent_le h P S R k).trans
  rw [hS]
  have ord : q ≤ (P \ R).card := by
    have := card_sdiff_add_card_inter P R
    have := card_le_card (inter_subset_right (s₁:=P) (s₂:=R))
    omega
  exact pow_le_pow_of_le_one (blur_nn hs _ _) (blur_one_le _ _ _ hs) ord

/-- Two size choices, then a prime slot and the two subsets. All
dependence of the slot on the revealed rows is accounted for. -/
theorem irregular_bound (h : Sampler t f A) (P : Finset (Fin n)) (hl : 0 < L)
    (hm : m ≤ n) {q : ℕ} (hq : q+m ≤ P.card) {u : ℝ} (hu : 0 ≤ u)
    (cost : ∀ s r : ℕ, L ≤ s → s < m → r ≤ s →
      (n.choose s : ℝ) * ((n.choose r : ℝ) * (blur n s 1 t)^q) ≤ u) :
    pr (fun w => ¬Regular (sample f w) P m L) ≤
      (n:ℝ) * (n * ((n*n+1 : ℝ) * u)) := by
  let event (s r : ℕ) (k : slots n) (w : Fin n → Ω) :=
    L ≤ s ∧ s < m ∧ r ≤ s ∧ shortSlice f P s r k w
  apply le_trans (b:=pr (fun w => ∃ s ∈ range n, ∃ r ∈ range n, ∃ k, event s r k w))
  · apply pr_mono
    intro w bad
    obtain ⟨S,hs,ls,R,hr,k,e⟩ := irregular_capture h P hl w bad
    exact ⟨S.card,mem_range.mpr (by omega),R.card,mem_range.mpr (by omega),k,hs,ls,hr,
      S,rfl,R,rfl,e⟩
  have a : ((range n).card : ℝ) = n := by simp
  have b : (Fintype.card (slots n) : ℝ) = n*n+1 := by simp [slots]
  apply le_trans (pr_index _ (a:=(n:ℝ)*((n*n+1:ℝ)*u)) ?_) (by rw [a])
  intro s _
  apply le_trans (pr_index _ (a:=(n*n+1:ℝ)*u) ?_) (by rw [a])
  intro r _
  apply le_trans (pr_all_index (a:=u) ?_) (by rw [b])
  intro k
  by_cases ok : L ≤ s ∧ s < m ∧ r ≤ s
  · obtain ⟨ls,sm,rs⟩ := ok
    apply le_trans _ (cost s r ls sm rs)
    exact (pr_mono (fun _ h => h.2.2.2)).trans
      (short_slice_bound h P s r q (by omega) (by omega) k)
  rw [pr_false (fun _ e => ok ⟨e.1,e.2.1,e.2.2.1⟩)]
  exact hu

end
end BD
