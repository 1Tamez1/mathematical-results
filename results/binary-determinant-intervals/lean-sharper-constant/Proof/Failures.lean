import Proof.ShortCount

/-! Detect one failure in a rationally nonsingular prefix, then use
conditional estimates only at strictly later rows. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

abbrev PF (p : Nat.Primes) := FieldAt (some p)

def defect {X : Type} [Fintype X] (A : Matrix X X ℤ) (p : Nat.Primes) :=
  Fintype.card X - (over (PF p) A).rank

def deficiency {X : Type} [Fintype X] (A : Matrix X X ℤ) (d : ℕ) :=
  ∀ p : Nat.Primes, defect A p ≤ d

variable {n : ℕ} [NeZero n] {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {m t l L a : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {f : Fin n → Ω → Fin n → ℤ}

lemma prefix_full (nz : A.det ≠ 0) (s : Finset (Fin n)) :
    finrank ℚ (rows ℚ A s) = s.card := by
  have all := (integer_det_test ℚ A).mp (by exact_mod_cast nz)
  have ss := rank_sup_le (rows ℚ A s) (rows ℚ A sᶜ)
  rw [← rows_union,union_compl,all] at ss
  have x := rows_rank_le (K:=ℚ) A s
  have y := rows_rank_le (K:=ℚ) A sᶜ
  have := card_add_card_compl s
  omega

def fails (A : Matrix (Fin n) (Fin n) ℤ) (p : Nat.Primes) (i : Fin n) :=
  vec (PF p) (A i) ∈ rows (PF p) A (Iio i)

lemma good_rank (p : Nat.Primes) (s : Finset (Fin n)) (h : ∀ i ∈ s, ¬ fails A p i) :
    finrank (PF p) (rows (PF p) A s) = s.card := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step i s lt ih =>
    have sub : s ⊆ Iio i := fun j hj => mem_Iio.mpr (lt j hj)
    have ne : i ∉ s := fun hi => (lt i hi).false
    have nf : vec (PF p) (A i) ∉ rows (PF p) A s :=
      fun hi => h i (mem_insert_self _ _) (rows_mono sub hi)
    rw [rows_insert,rank_grow nf,card_insert_of_notMem ne,ih]
    exact fun j hj => h j (mem_insert_of_mem hj)

lemma many_failures (p : Nat.Primes) (stop : Fin n)
    (hu : n < defect A p + stop.val - a) :
    ∃ (i : Fin n) (s : Finset (Fin n)), fails A p i ∧ s.card = a ∧
      ∀ j ∈ s, i < j ∧ j < stop ∧ fails A p j := by
  let r := (Iio stop).filter (fails A p)
  have g : ∀ i ∈ (Iio stop) \ r, ¬fails A p i := by
    intro i hi h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have rank := finrank_mono (rows_mono (K:=PF p) (A:=A) (subset_univ ((Iio stop) \ r)))
  rw [good_rank p _ g,← rank_over] at rank
  have sub : r ⊆ Iio stop := filter_subset _ _
  rw [card_sdiff,inter_eq_left.mpr sub,Fin.card_Iio] at rank
  rw [defect,Fintype.card_fin] at hu
  have big : a < r.card := by omega
  have hn := card_pos.mp (show 0 < r.card by omega)
  let i := r.min' hn
  have hi : i ∈ r := min'_mem r hn
  obtain ⟨s,hs,sz⟩ := exists_subset_card_eq
    (show a ≤ (r.erase i).card by rw [card_erase_of_mem hi]; omega)
  refine ⟨i,s,(mem_filter.mp hi).2,sz,?_⟩
  intro j hj
  obtain ⟨ne,hj⟩ := mem_erase.mp (hs hj)
  exact ⟨lt_of_le_of_ne (min'_le r _ hj) ne.symm,mem_Iio.mp (sub hj),(mem_filter.mp hj).2⟩

def listed (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (k : slots n) : Place :=
  candidates ((Iic i).image A) (Fin.cast (by simp) k)

lemma failure_list (b : Binary A) (nz : A.det ≠ 0) (p : Nat.Primes) (i : Fin n)
    (h : fails A p i) : ∃ k, listed A i k = some p := by
  have bit : IsBitSet ((Iic i).image A) := by
    intro v hv j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact b x j
  have lt : finrank (PF p) (rows (PF p) A (Iic i)) < finrank ℚ (rows ℚ A (Iic i)) := by
    rw [prefix_full nz,Fin.card_Iic,← Iio_insert,rows_insert,grow,
      sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
    have r := rows_rank_le (K:=PF p) A (Iio i)
    rw [Fin.card_Iio] at r
    exact Nat.lt_succ_of_le r
  obtain ⟨k,hk⟩ := candidate_drop _ p bit (by rw [rows_image,rows_image]; exact lt)
  refine ⟨Fin.cast (by simp) k,?_⟩
  unfold listed
  refine Eq.trans ?_ hk
  congr 1

def halfway (n : ℕ) [NeZero n] : Fin n := ⟨n/2,by have := NeZero.ne n; omega⟩

lemma spread_prefix (p : Place) (reg : Regular A (Iio (halfway n)) m L)
    (hm : m+l ≤ n/2) (j : Fin n) (hj : j.val+l+L ≤ n) :
    Spread (rows (FieldAt p) A (Iio j)) m l := by
  intro W sub hW
  have rs := rows_rank_le (K:=FieldAt p) A (Iio j)
  rw [Fin.card_Iio] at rs
  by_cases mid : halfway n ≤ j
  · exact reg p W ((rows_mono (Iio_subset_Iio mid)).trans sub) (by rw [Fintype.card_fin]; omega)
  have jt : j.val < n/2 := lt_of_not_ge mid
  have x := outside_bound W
  rw [Fintype.card_fin] at x
  omega

def nextTest (f : Fin n → Ω → Fin n → ℤ) (i : Fin n) (k : slots n)
    (j : Fin n) (w : Fin n → Ω) : Test n :=
  let p := listed (sample f w) i k
  ⟨p,rows (FieldAt p) (sample f w) (Iio j)⟩

lemma nextTest_seen {i j r : Fin n} {k : slots n} (lt : i < j) (le : j ≤ r)
    (w : Fin n → Ω) (x : Ω) : nextTest f i k j (Function.update w r x) = nextTest f i k j w := by
  have eq : listed (sample f (Function.update w r x)) i k = listed (sample f w) i k := by
    have u : (Iic i).image (sample f (Function.update w r x)) = (Iic i).image (sample f w) := by
      apply image_congr
      intro v hv
      exact sample_unchanged _ _ (((mem_Iic.mp hv).trans_lt lt).trans_le le).ne _
    rw [listed,listed,u]
  unfold nextTest
  rw [eq]
  have v : ∀ a ∈ Iio j, sample f (Function.update w r x) a = sample f w a :=
    fun a ha => sample_unchanged _ _ ((mem_Iio.mp ha).trans_le le).ne _
  simp only [rows_congr v]

def repeats (f : Fin n → Ω → Fin n → ℤ) (m l : ℕ) (i : Fin n) (k : slots n)
    (s : Finset (Fin n)) (w : Fin n → Ω) :=
  (∀ j ∈ s, i < j) ∧ ∀ j ∈ s, (nextTest f i k j w).hit m l (f j (w j))

lemma repeats_bound (h : Sampler t f A) (hm : m ≤ n) (i : Fin n) (k : slots n)
    (s : Finset (Fin n)) :
    pr (repeats f m l i k s) ≤ (blur n m l t)^s.card := by
  by_cases u : ∀ j ∈ s, i < j
  · apply le_trans _ (conditional_tests (l:=l) h hm (nextTest f i k) s
      (fun j hj _ _ le => nextTest_seen (u j hj) le))
    exact pr_mono fun _ hw => hw.2
  rw [pr_false (fun _ hw => u hw.1)]
  exact pow_nonneg (blur_nn hm _ _) _

theorem repeated_capture (hm : m+l ≤ n/2) (hl : 0 < l)
    (w : Fin n → Ω) (b : Binary (sample f w)) (reg : Regular (sample f w) (Iio (halfway n)) m L)
    (nz : (sample f w).det ≠ 0) (bad : ¬ deficiency (sample f w) (l+L+a)) :
    ∃ (i : Fin n) (k : slots n) (s : Finset (Fin n)), s.card = a ∧ repeats f m l i k s w := by
  unfold deficiency at bad
  push_neg at bad
  obtain ⟨p,fail⟩ := bad
  have ub : defect (sample f w) p ≤ n := by rw [defect,Fintype.card_fin]; omega
  let stop : Fin n := ⟨n-(l+L),by omega⟩
  obtain ⟨i,s,fi,sz,hits⟩ := many_failures (A:=sample f w) (a:=a) p stop (by dsimp [stop]; omega)
  obtain ⟨k,hk⟩ := failure_list b nz p i fi
  refine ⟨i,k,s,sz,fun j hj => (hits j hj).1,?_⟩
  intro j hj
  obtain ⟨_,lt,hf⟩ := hits j hj
  have ord : j.val < n-(l+L) := lt
  unfold nextTest
  rw [hk]
  exact ⟨spread_prefix (some p) reg hm j (by omega),hf⟩

theorem repeated_bound (h : Sampler t f A) (hm : m+l ≤ n/2) (hl : 0 < l) (L a : ℕ) :
    pr (fun w => Regular (sample f w) (Iio (halfway n)) m L ∧ (sample f w).det ≠ 0 ∧
      ¬ deficiency (sample f w) (l+L+a)) ≤
      (n:ℝ) * ((n*n+1 : ℝ) * ((n.choose a : ℝ) * (blur n m l t)^a)) := by
  apply le_trans (b:=pr (fun w => ∃ (i : Fin n) (k : slots n) (s : Finset (Fin n)),
    s.card = a ∧ repeats f m l i k s w))
  · exact pr_mono fun w hb => repeated_capture hm hl w (h.binary w) hb.1 hb.2.1 hb.2.2
  apply le_trans (pr_all_index (a:=((n*n+1 : ℝ) * ((n.choose a : ℝ) * (blur n m l t)^a))) ?_)
    (by rw [Fintype.card_fin])
  intro i
  apply le_trans (pr_all_index (a:=((n.choose a : ℝ) * (blur n m l t)^a)) ?_)
    (by simp [slots])
  intro k
  apply pr_powerset
  intro s sz
  simpa only [sz] using repeats_bound (l:=l) h (show m ≤ n by omega) i k s

end
end BD
