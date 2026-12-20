import Channel.StairTree

/-! No integration is needed to construct the staircase. The supremum
of the completed masses lies below every upper count, agrees with a
dyadic count on each gap, and has the desired modulus up to a factor 4. -/
namespace Channel.Modulus.Lengths
open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section

variable {ω : ℝ → ℝ} (A : Lengths ω) {a x y : ℝ} {n : ℕ}

def stairs (x : ℝ) := sSup (Set.range (fun n => A.lower n x))

lemma bounded_counts (x : ℝ) : BddAbove (Set.range (fun n => A.lower n x)) :=
  ⟨1,by rintro _ ⟨n,rfl⟩; exact (A.brackets n x).trans (A.upper_one n x)⟩

lemma above (x : ℝ) (n : ℕ) : A.lower n x ≤ A.stairs x :=
  le_csSup (A.bounded_counts x) (show A.lower n x ∈ Set.range (fun j => A.lower j x) from ⟨n,rfl⟩)

lemma nonneg (x : ℝ) : 0 ≤ A.stairs x :=
  (mul_nonneg (Nat.cast_nonneg _) (weight_pos 0).le).trans (A.above x 0)

lemma unit (x : ℝ) : A.stairs x ≤ 1 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  exact (A.brackets n x).trans (A.upper_one n x)

lemma sorted : Monotone A.stairs := by
  intro x y g
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  refine le_trans ?_ (A.above y n)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (fun i h => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp h).2.trans g⟩))) (weight_pos n).le

variable (s : Shape ω)
include s

lemma below_upper (x : ℝ) (n : ℕ) : A.stairs x ≤ A.upper n x := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨m,rfl⟩
  exact (A.lower_chain s x (le_max_left m n)).trans
    ((A.brackets _ x).trans (A.upper_chain s x (le_max_right m n)))

lemma zero : A.stairs 0 = 0 := by
  have e : A.begun 0 0 = ∅ := by
    exact filter_eq_empty_iff.mpr fun w _ => not_lt.mpr (A.start_nonneg s 0 w)
  exact le_antisymm ((A.below_upper s 0 0).trans_eq (by simp [upper,e])) (A.nonneg 0)

lemma positive (u : 0 < x) : 0 < A.stairs x := by
  obtain ⟨n,lt⟩ := A.below s u
  obtain ⟨w,e⟩ := A.first n
  have v : 0 < (A.ended n x).card :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by simpa [finish,e] using lt.le⟩⟩
  exact (mul_pos (Nat.cast_pos.mpr v) (weight_pos n)).trans_le (A.above x n)

lemma few (x : ℝ) (n : ℕ) :
    (univ.filter (fun w : Word n => A.start n w < x ∧ x < A.finish n w)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨p,q⟩ := (mem_filter.mp hi).2
  obtain ⟨v,u⟩ := (mem_filter.mp hj).2
  by_contra e
  exact (A.separated s n e).elim (fun h => (v.trans q).not_ge h)
    (fun h => (p.trans u).not_ge h)

lemma few_more (u : y-x ≤ A.d n) :
    (univ.filter (fun w : Word n => x ≤ A.start n w ∧ A.start n w < y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨p,q⟩ := (mem_filter.mp hi).2
  obtain ⟨v,g⟩ := (mem_filter.mp hj).2
  by_contra e
  rcases A.separated s n e with h|h <;> unfold finish at h <;> linarith

lemma difference (u : y-x ≤ A.d n) :
    A.stairs y ≤ A.stairs x + 2 * weight n := by
  let U := univ.filter (fun w : Word n => A.start n w < x ∧ x < A.finish n w)
  let V := univ.filter (fun w : Word n => x ≤ A.start n w ∧ A.start n w < y)
  have incl : A.begun n y ⊆ A.ended n x ∪ (U ∪ V) := by
    intro w h
    by_cases v : A.finish n w ≤ x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩)
    apply mem_union_right
    rcases lt_or_ge (A.start n w) x with g|g
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g,lt_of_not_ge v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g,(mem_filter.mp h).2⟩)
  have f : (A.begun n y).card ≤ (A.ended n x).card + 2 :=
    (card_le_card incl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le U V).trans
        (Nat.add_le_add (A.few s x n) (A.few_more s u))) _))
  have g : ((A.begun n y).card:ℝ) ≤ (A.ended n x).card + 2 := by exact_mod_cast f
  refine (A.below_upper s y n).trans ?_
  have h := mul_le_mul_of_nonneg_right g (weight_pos n).le
  rw [add_mul] at h
  exact h.trans (add_le_add (A.above x n) le_rfl)

lemma modulus (q : 0 ≤ a) (va : a ≤ 1) (u : y ≤ x+a) :
    A.stairs y ≤ A.stairs x + 4*ω a := by
  have nn := q.trans (s.lower _ ⟨q,va⟩)
  rcases q.eq_or_lt with z|z
  · rw [← z,add_zero] at u
    exact (A.sorted u).trans (le_add_of_nonneg_right (by positivity))
  rcases lt_or_ge a (A.d 0) with p|p
  · obtain ⟨n,e,b⟩ := A.scale s z p
    have r := s.mono (A.mem (n+1)) ⟨q,va⟩ e
    rw [A.value] at r
    exact (A.difference s (n:=n) (by linarith)).trans
      (add_le_add le_rfl (by linarith [weight_next n]))
  have r := s.mono (A.mem 0) ⟨q,va⟩ p
  rw [A.value,weight,pow_zero] at r
  linarith [A.unit y,A.nonneg x]

end
end Channel.Modulus.Lengths

