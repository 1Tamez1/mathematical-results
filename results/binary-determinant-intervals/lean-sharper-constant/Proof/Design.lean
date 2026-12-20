import Proof.Bands

/-! A recursive signed array. At a fixed time each row uses exactly
one column on the stated support and no columns elsewhere. -/
namespace BD.Seq
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {s t : Prop} {u : X → ℤ} {v : Y → ℤ}

structure Line (u : X → ℤ) (s : Prop) : Prop where
  live : s → ∃ j, unitSign (u j) ∧ ∀ l, l ≠ j → u l = 0
  dead : ¬s → ∀ j, u j = 0

lemma Line.neg (h : Line u s) : Line (fun j => -u j) s := by
  constructor
  · intro hs
    obtain ⟨j,hj,h0⟩ := h.live hs
    refine ⟨j,?_,fun l hl => by simp [h0 l hl]⟩
    rcases hj with e|e <;> norm_num [unitSign,e]
  intro hs j
  simp [h.dead hs]

lemma Line.both (f : X ⊕ Y → ℤ)
    (h : Line (fun j => f (.inl j)) s) (g : Line (fun j => f (.inr j)) t)
    (d : t → ¬s) : Line f (s ∨ t) := by
  constructor
  · rintro (a|a)
    · obtain ⟨j,hj,h0⟩ := h.live a
      refine ⟨.inl j,hj,?_⟩
      rintro (l|l) ne
      · exact h0 l (by simpa using ne)
      exact g.dead (fun b => d b a) l
    obtain ⟨j,hj,h0⟩ := g.live a
    refine ⟨.inr j,hj,?_⟩
    rintro (l|l) ne
    · exact h.dead (d a) l
    exact h0 l (by simpa using ne)
  rintro a (l|l)
  · exact h.dead (fun b => a (.inl b)) l
  exact g.dead (fun b => a (.inr b)) l

variable {N : ℕ} [NeZero N] [Fintype X] [DecidableEq X]

abbrev ArrayOn (X : Type) (N : ℕ) := X → X → Wave N

structure Design (F : ArrayOn X N) (S : ZMod N → Prop) (a : Wave N) : Prop where
  flip : ∀ i j, F i j = bar (F j i)
  line : ∀ i x, Line (fun j => F i j x) (S x)
  cross : ∀ i j d, (∑ l, corr (F i l) (F j l) d) = if i=j then a d else 0

def lane (p : Wave N) (i j : X) : Wave N := if i=j then p else 0

def enlarge (F : ArrayOn X N) (p : Wave N) : ArrayOn (X ⊕ X) N
  | .inl i, .inl j => F i j
  | .inl i, .inr j => lane p i j
  | .inr i, .inl j => lane (bar p) i j
  | .inr i, .inr j => -F i j

omit [NeZero N] [Fintype X] in
lemma lane_line {p : Wave N} {S : ZMod N → Prop} (hp : Fits p S)
    (i : X) (x : ZMod N) : Line (fun j => lane p i j x) (S x) := by
  constructor
  · intro h
    refine ⟨i,by simpa [lane] using (hp x).1 h,?_⟩
    intro l hl
    simp [lane,Ne.symm hl]
  intro h j
  by_cases e : i = j <;> simp [lane,e,(hp x).2 h]

omit [NeZero N] in
lemma bar_bar (p : Wave N) : bar (bar p) = p := by ext; simp [bar]

omit [NeZero N] in
lemma bar_zero : bar (0:Wave N) = 0 := rfl

omit [NeZero N] in
lemma bar_neg (p : Wave N) : bar (-p) = -bar p := rfl

omit [NeZero N] in
lemma Fits.barred {p : Wave N} {S : ZMod N → Prop} (hp : Fits p S)
    (hs : ∀ x, S (-1-x) ↔ S x) : Fits (bar p) S := by
  intro x
  rw [← hs x]
  exact hp _

lemma corr_neg_left (p r : Wave N) (d : ZMod N) :
    corr (-p) r d = -corr p r d := by simp [corr,sum_neg_distrib]

lemma corr_neg_right (p r : Wave N) (d : ZMod N) :
    corr p (-r) d = -corr p r d := by simp [corr,sum_neg_distrib]

lemma corr_lane_left (p : Wave N) (f : X → Wave N) (i : X) (d : ZMod N) :
    (∑ l, corr (lane p i l) (f l) d) = corr p (f i) d := by
  rw [Fintype.sum_eq_single i]
  · simp [lane]
  intro j hj
  simp [lane,Ne.symm hj,corr]

lemma corr_lane_right (p : Wave N) (f : X → Wave N) (i : X) (d : ZMod N) :
    (∑ l, corr (f l) (lane p i l) d) = corr (f i) p d := by
  rw [Fintype.sum_eq_single i]
  · simp [lane]
  intro j hj
  simp [lane,Ne.symm hj,corr]

lemma corr_lane (p : Wave N) (i j : X) (d : ZMod N) :
    (∑ l, corr (lane p i l) (lane p j l) d) =
      if i=j then corr p p d else 0 := by
  rw [corr_lane_right]
  by_cases h : i=j <;> simp [h,lane,corr]

theorem Design.extend {F : ArrayOn X N} {S T : ZMod N → Prop} {a p : Wave N}
    (h : Design F S a) (hp : Fits p T) (hs : ∀ x, T (-1-x) ↔ T x)
    (disj : ∀ x, T x → ¬S x) :
    Design (enlarge F p) (fun x => S x ∨ T x) (fun d => a d + corr p p d) := by
  constructor
  · rintro (i|i) (j|j)
    · exact h.flip i j
    · by_cases e : i=j <;> simp [enlarge,lane,e,Ne.symm,bar_bar,bar_zero]
    · by_cases e : i=j <;> simp [enlarge,lane,e,Ne.symm,bar_zero]
    change -F i j = bar (-F j i)
    rw [bar_neg,← h.flip]
  · rintro (i|i) x
    · exact Line.both _ (h.line i x) (lane_line hp i x) (disj x)
    rw [or_comm]
    exact Line.both _ (lane_line (hp.barred hs) i x) (h.line i x).neg (fun u v => disj x v u)
  rintro (i|i) (j|j) d
  · simp only [Fintype.sum_sum_type,enlarge,h.cross,corr_lane,Sum.inl.injEq]
    split <;> simp
  · simp only [Fintype.sum_sum_type,enlarge,corr_lane_left,corr_lane_right,
      corr_neg_right,sum_neg_distrib,reduceCtorEq,↓reduceIte]
    rw [h.flip i j,corr_bar,add_neg_cancel]
  · simp only [Fintype.sum_sum_type,enlarge,corr_lane_left,corr_lane_right,
      corr_neg_left,sum_neg_distrib,reduceCtorEq,↓reduceIte]
    rw [h.flip j i,corr_bar,add_neg_cancel]
  simp only [Fintype.sum_sum_type,enlarge,corr_neg_left,corr_neg_right,neg_neg,h.cross,
    corr_lane,corr_bar,Sum.inr.injEq]
  split <;> simp [add_comm]

end
end BD.Seq
