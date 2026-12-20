import Channel.ScalarCut

/-! A sharp separator count in a square. Mark d < q sites. If every
axis-parallel segment between differently colored sites contains a
mark, some color has at most d(d+1)/2 sites. -/
namespace Channel.Square
open Finset
open scoped Classical
noncomputable section

abbrev Site (q : ℕ) := Fin q × Fin q

variable {q : ℕ} {A D : Finset (Site q)}

def triangle (q : ℕ) := ∑ i ∈ range q, i

lemma double (q : ℕ) : 2*triangle q + q = q*q := by
  induction q with
  | zero => simp [triangle]
  | succ q ih =>
    unfold triangle at *
    rw [sum_range_succ]
    nlinarith

def Seg (i j k : Fin q) := i ≤ k ∧ k ≤ j ∨ j ≤ k ∧ k ≤ i

lemma Seg.same {i t : Fin q} (g : Seg i i t) : t = i := by
  unfold Seg at g
  omega

lemma Seg.flip {i j k : Fin q} (g : Seg i j k) : Seg j i k := Or.symm g

def Barrier (A D : Finset (Site q)) :=
  ∀ x ∈ A, ∀ y ∉ A, ∃ z ∈ D, Seg x.1 y.1 z.1 ∧ Seg x.2 y.2 z.2

lemma Barrier.other (b : Barrier A D) : Barrier Aᶜ D := by
  intro x hx y hy
  obtain ⟨z,h,t,u⟩ := b y (by simpa using hy) x (mem_compl.mp hx)
  exact ⟨z,h,t.flip,u.flip⟩

def order (s i : Fin q) := if i ≤ s then s.val-i.val else i.val

lemma order_inj (s : Fin q) : Function.Injective (order s) := by
  intro i j h
  unfold order at h
  split_ifs at h <;> omega

lemma between {i s t : Fin q} (z : Seg i s t) : order s t ≤ order s i := by
  unfold Seg at z
  unfold order
  split_ifs <;> omega

def prefixSet (D : Finset (Site q)) (s i : Fin q) :=
  D.filter fun z => order s z.1 ≤ order s i

def row (A : Finset (Site q)) (i : Fin q) := univ.filter fun j => (i,j) ∈ A

lemma row_count (A : Finset (Site q)) : ∑ i, (row A i).card = A.card := by
  have t : A = univ.filter (fun z => z ∈ A) := by ext; simp
  conv_rhs => rw [t]
  simp only [row,card_filter,Fintype.sum_prod_type]

def active (A : Finset (Site q)) := univ.filter fun i => (row A i).Nonempty

lemma room (b : Barrier A D) {s : Fin q} (e : ∀ j, (s,j) ∉ A) (i : Fin q) :
    (row A i).card ≤ (prefixSet D s i).card := by
  refine le_trans (b:=(image Prod.snd (prefixSet D s i)).card) (card_le_card ?_) card_image_le
  intro j u
  obtain ⟨z,h,t,g⟩ := b _ (mem_filter.mp u).2 _ (e j)
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨h,between t⟩,g.same⟩

lemma occupied (b : Barrier A D) {c : Fin q} (e : ∀ j, (j,c) ∉ A)
    {i : Fin q} (u : i ∈ active A) : ∃ z ∈ D, z.1 = i := by
  obtain ⟨j,h⟩ := (mem_filter.mp u).2
  obtain ⟨z,h,t,_⟩ := b _ (mem_filter.mp h).2 _ (e i)
  exact ⟨z,h,t.same⟩

lemma increasing (b : Barrier A D) {c : Fin q} (e : ∀ j, (j,c) ∉ A)
    {s i j : Fin q} (p : order s i < order s j) (u : j ∈ active A) :
    (prefixSet D s i).card < (prefixSet D s j).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨g,f⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨g,f.trans p.le⟩
  intro h
  obtain ⟨z,g,q⟩ := occupied b e u
  have a := (mem_filter.mp (h (show z ∈ prefixSet D s j from
    mem_filter.mpr ⟨g,by rw [q]⟩))).2
  rw [q] at a
  exact p.not_ge a

theorem partial_count (b : Barrier A D) {s c : Fin q}
    (e : ∀ j, (s,j) ∉ A) (f : ∀ j, (j,c) ∉ A) :
    A.card ≤ triangle (D.card+1) := by
  let L (i) := (prefixSet D s i).card
  have sub : (active A).image L ⊆ range (D.card+1) := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  have inj : Set.InjOn L ↑(active A) := by
    intro i hi j hj eq
    rcases lt_trichotomy (order s i) (order s j) with z|z|z
    · exact ((increasing b f z hj).ne eq).elim
    · exact order_inj s z
    exact ((increasing b f z hi).ne eq.symm).elim
  rw [← row_count]
  calc
    _ = ∑ i ∈ active A, (row A i).card := by
      symm
      exact sum_subset (subset_univ _) fun i h t =>
        card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun v => t (mem_filter.mpr ⟨h,v⟩)))
    _ ≤ ∑ i ∈ active A, L i := sum_le_sum fun i _ => room b e i
    _ = ∑ i ∈ (active A).image L, i := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _

lemma missing (d : D.card < q) (f : Site q → Fin q) : ∃ i, ∀ z ∈ D, f z ≠ i := by
  have l : (D.image f).card < (univ : Finset (Fin q)).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt d
  obtain ⟨i,_,t⟩ := exists_mem_notMem_of_card_lt_card l
  exact ⟨i,fun z g e => t (mem_image.mpr ⟨z,g,e⟩)⟩

lemma empty_cross (b : Barrier A D) {s c : Fin q}
    (p : ∀ z ∈ D, z.1 ≠ s) (t : ∀ z ∈ D, z.2 ≠ c) (u : (s,c) ∉ A) :
    A.card ≤ triangle (D.card+1) := by
  apply partial_count b (s:=s) (c:=c)
  · intro i h
    obtain ⟨z,g,w,_⟩ := b _ h _ u
    exact p z g w.same
  intro i h
  obtain ⟨z,g,_,w⟩ := b _ h _ u
  exact t z g w.same

theorem count (b : Barrier A D) (d : D.card < q) :
    A.card ≤ triangle q ∨ Aᶜ.card ≤ triangle q := by
  obtain ⟨s,h⟩ := missing d Prod.fst
  obtain ⟨c,g⟩ := missing d Prod.snd
  have e : triangle (D.card+1) ≤ triangle q :=
    sum_le_sum_of_subset_of_nonneg (range_mono d) fun _ _ _ => Nat.zero_le _
  by_cases a : (s,c) ∈ A
  · exact Or.inr ((empty_cross b.other h g (notMem_compl.mpr a)).trans e)
  exact Or.inl ((empty_cross b h g a).trans e)

end
end Channel.Square
