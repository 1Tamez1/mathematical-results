import Channel.Grid

/-! Exact discretization of simultaneous real difference comparisons.
On a finite set we keep the integer parts and encode the relative order
of the fractional parts, including ties. -/
namespace Channel.Sample
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {a b v w N : ℕ}

lemma lex_nat (h : v < N) (g : w < N) :
    N*a+v ≤ N*b+w ↔ a < b ∨ (a = b ∧ v ≤ w) := by
  rcases lt_trichotomy a b with t|t|t
  · have u := Nat.mul_le_mul_left N t
    rw [Nat.mul_succ] at u
    exact iff_of_true (by omega) (Or.inl t)
  · subst b; simp
  have u := Nat.mul_le_mul_left N t
  rw [Nat.mul_succ] at u
  exact iff_of_false (by omega) (by omega)

lemma lex_real {x y : ℝ} (u : 0 ≤ x) (h : x < 1) (v : 0 ≤ y) (g : y < 1) :
    (a:ℝ)+x ≤ b+y ↔ a < b ∨ (a = b ∧ x ≤ y) := by
  rcases lt_trichotomy a b with t|t|t
  · have z : (a:ℝ)+1 ≤ b := by exact_mod_cast t
    exact iff_of_true (by linarith) (Or.inl t)
  · subst b; simp
  have z : (b:ℝ)+1 ≤ a := by exact_mod_cast t
  exact iff_of_false (by linarith) (by omega)

def lowerSet (x : ι → ℝ) (i : ι) := univ.filter (fun j => x j < x i)
def pos (x : ι → ℝ) (i : ι) := (lowerSet x i).card

lemma pos_lt (x : ι → ℝ) (i : ι) : pos x i < Fintype.card ι := by
  rw [← card_univ]
  exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨i,mem_univ _,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩)

lemma pos_mono (x : ι → ℝ) {i j : ι} (h : x i ≤ x j) :
    lowerSet x i ⊆ lowerSet x j := by
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.trans_le h⟩

lemma pos_iff (x : ι → ℝ) (i j : ι) : pos x i ≤ pos x j ↔ x i ≤ x j := by
  refine ⟨?_,fun h => card_le_card (pos_mono x h)⟩
  intro p
  by_contra! h
  apply (not_lt_of_ge p)
  exact card_lt_card ((ssubset_iff_of_subset (pos_mono x h.le)).mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,fun a => (lt_irrefl _) (mem_filter.mp a).2⟩)

def rest (x : ι → ℝ) (i : ι) := x i - ⌊x i⌋₊

omit [Fintype ι] in
lemma rest_prop {x : ι → ℝ} (a : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ rest x i ∧ rest x i < 1 := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le (a i)),sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

def ordinal (x : ι → ℝ) (i : ι) := Fintype.card ι * ⌊x i⌋₊ + pos (rest x) i

lemma ordinal_iff {x : ι → ℝ} (a : ∀ i, 0 ≤ x i) (i j : ι) (m : ℕ) :
    ordinal x i ≤ ordinal x j + Fintype.card ι * m ↔ x i ≤ x j + m := by
  have p := rest_prop a i
  have q := rest_prop a j
  have f := lex_real (a:=⌊x i⌋₊) (b:=⌊x j⌋₊+m) p.1 p.2 q.1 q.2
  rw [show (⌊x i⌋₊:ℝ)+rest x i = x i by unfold rest; ring,
    show ((⌊x j⌋₊+m:ℕ):ℝ)+rest x j = x j+m by rw [Nat.cast_add]; unfold rest; ring] at f
  rw [ordinal,ordinal,add_right_comm (_*_) (pos _ j) _,← Nat.mul_add,
    lex_nat (pos_lt _ i) (pos_lt _ j),pos_iff]
  exact f.symm

lemma ordinal_le {x : ι → ℝ} (a : ∀ i, 0 ≤ x i) (i : ι) (b : x i ≤ N) :
    ordinal x i ≤ Fintype.card ι * N := by
  have u : ⌊x i⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le (a i)).trans b
  rcases u.eq_or_lt with h|h
  · have low : x i = N := b.antisymm (by simpa only [h] using Nat.floor_le (a i))
    have z : rest x i = 0 := by rw [rest,h,low,sub_self]
    have w : lowerSet (rest x) i = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun j g =>
        (not_lt_of_ge (rest_prop a j).1) ((mem_filter.mp g).2.trans_eq z)
    simp [ordinal,pos,w,h]
  have v := Nat.mul_le_mul_left (Fintype.card ι) h
  rw [Nat.mul_succ] at v
  exact (Nat.add_le_add_left (pos_lt (rest x) i).le _).trans v

end
end Channel.Sample
