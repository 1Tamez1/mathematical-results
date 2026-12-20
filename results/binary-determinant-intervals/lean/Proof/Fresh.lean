import Proof.FairColumns

/-! No new short supports using the appended columns. The prime and
subspace are chosen from the certificate rows before testing a fresh bit. -/
namespace BD.Fair
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

structure Signal (X Y : Type) where
  p : Place
  V : Submodule (FieldAt p) (X ⊕ Y → FieldAt p)

def Signal.hit (z : Signal X Y) (v : X → ℤ) (w : Y → Bool) :=
  (∃ i : Y, axis (FieldAt z.p) (Sum.inr i) ∉ z.V) ∧
  vec (FieldAt z.p) (Sum.elim v (bitrow w)) ∈ z.V

lemma Signal.miss (z : Signal X Y) (v : X → ℤ) :
    pr (z.hit v) ≤ 1/2 := by
  by_cases h : ∃ i : Y, axis (FieldAt z.p) (Sum.inr i) ∉ z.V
  · obtain ⟨i,hi⟩ := h
    apply fair_bit i
    intro w a b
    have d := z.V.sub_mem a.2 b.2
    have e : (Sum.elim v (bitrow (Function.update w i true))) -
        Sum.elim v (bitrow (Function.update w i false)) = Pi.single (Sum.inr i) 1 := by
      ext (j|j)
      · simp
      change (bitrow (Function.update w i true) - bitrow (Function.update w i false)) j = _
      rw [bitrow_diff]
      simp [Pi.single_apply]
    rw [←vec_sub,e,vec_single] at d
    exact hi (by simpa [axis] using d)
  rw [pr_false (fun w e => h e.1)]; norm_num

def signal (B : Matrix (X ⊕ Y) (X ⊕ Y) ℤ) (S R : Finset (X ⊕ Y))
    (e : slots (Fintype.card (X ⊕ Y))) : Signal X Y :=
  let p := candidates (bag B S R) e
  ⟨p,screen (FieldAt p) B S R⟩

lemma signal_eq {B C : Matrix (X ⊕ Y) (X ⊕ Y) ℤ} {S R : Finset (X ⊕ Y)}
    {e : slots (Fintype.card (X ⊕ Y))} (eq : ∀ i ∈ R, B i = C i) :
    signal B S R e = signal C S R e := by
  have bi : bag B S R = bag C S R := by
    rw [bag,bag,image_congr (s:=R) (f:=B) (g:=C) eq]
  unfold signal screen
  rw [bi]
  simp only [rows_congr eq]

def fresh (R : Finset (X ⊕ Y)) := univ.filter (fun i : X => Sum.inl i ∉ R)

lemma fresh_size (R : Finset (X ⊕ Y)) :
    Fintype.card X ≤ (fresh R).card + R.card := by
  have h : topSet X Y ⊆ (fresh R).map Function.Embedding.inl ∪ R := by
    rintro (i|i) hi
    · by_cases hi : Sum.inl i ∈ R
      · exact mem_union_right _ hi
      apply mem_union_left
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (top_right _ hi).elim
  simpa using (card_le_card h).trans (card_union_le _ _)

lemma binary_start {A : Matrix X X ℤ} (b : Binary A) (w : X → Y → Bool) :
    Binary (start A (columns w)) := binary_blocks b (columns_bit _) binary_zero binary_one

def flagged (A : Matrix X X ℤ) (m : ℕ) (w : X → Y → Bool) :=
  ∃ S : Finset (X ⊕ Y), S.card < m ∧ (∃ i : Y, Sum.inr i ∈ S) ∧
  ∃ p : Place, Hidden (FieldAt p) (start A (columns w)) S (topSet X Y)

def probe (A : Matrix X X ℤ) (S R : Finset (X ⊕ Y))
    (e : slots (Fintype.card (X ⊕ Y))) (w : X → Y → Bool) :=
  ∀ i ∈ fresh R, (signal (start A (columns w)) S R e).hit (A i) (w i)

lemma detect {A : Matrix X X ℤ} {w : X → Y → Bool} {m : ℕ}
    (b : Binary A) (h : flagged A m w) :
    ∃ S : Finset (X ⊕ Y), S.card < m ∧ ∃ R : Finset (X ⊕ Y), R.card ≤ S.card ∧
    ∃ e, probe A S R e w := by
  obtain ⟨S,hs,⟨j,hj⟩,p,hp⟩ := h
  obtain ⟨R,_,sz,q,⟨e,he⟩,u,t⟩ := support_certificate (binary_start b w) ⟨_,hj⟩ p hp
  refine ⟨S,hs,R,sz,e,?_⟩
  have eq : signal (start A (columns w)) S R e =
      ⟨q,screen (FieldAt q) (start A (columns w)) S (topSet X Y)⟩ := by
    unfold signal; rw [he]; simp only [t]
  intro i _
  rw [eq]
  refine ⟨⟨j,u _ hj⟩,?_⟩
  have a : start A (columns w) (Sum.inl i) = Sum.elim (A i) (bitrow (w i)) := by
    ext (j|j) <;> rfl
  rw [←a]
  exact screen_rows (mem_rows (top_left i))

lemma probe_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (S R : Finset (Fin n ⊕ Y))
    (e : slots (Fintype.card (Fin n ⊕ Y))) :
    pr (probe A S R e) ≤ (1/2:ℝ)^(fresh R).card := by
  let Q (w : Fin n → Y → Bool) := signal (start A (columns w)) S R e
  have eq (i) (hi : i ∈ fresh R) (w : Fin n → Y → Bool) (x) :
      Q (Function.update w i x) = Q w := by
    apply signal_eq
    rintro (j|j) hj
    · have h : j ≠ i := by rintro rfl; exact (mem_filter.mp hi).2 hj
      ext (k|k)
      · rfl
      change bitrow (Function.update w i x j) k = bitrow (w j) k
      rw [Function.update_of_ne h]
    ext (k|k) <;> rfl
  apply pr_many (fun i w => (Q w).hit (A i) (w i)) (fresh R) (by norm_num)
  · intro i _ j hj lt w x hx
    rwa [eq j hj,Function.update_of_ne lt.ne] at hx
  intro i hi w
  simp only [eq i hi w,Function.update_self]
  exact Signal.miss _ _

end
end BD.Fair
