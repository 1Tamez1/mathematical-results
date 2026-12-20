import Proof.Support

/-! Conditional tests use only past or disjoint seeds. The prime, the
subspace and the spread check may all depend on the revealed data. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {n : ℕ} [NeZero n] {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {m l t L : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {f : Fin n → Ω → Fin n → ℤ}

structure Test (n : ℕ) where
  p : Place
  V : Submodule (FieldAt p) (Fin n → FieldAt p)

def Test.hit (q : Test n) (m l : ℕ) (x : Fin n → ℤ) :=
  Spread q.V m l ∧ vec (FieldAt q.p) x ∈ q.V

lemma Test.chance (q : Test n) (h : Sampler t f A) (i : Fin n) (hm : m ≤ n) :
    pr (fun x => q.hit m l (f i x)) ≤ blur n m l t := by
  by_cases hv : Spread q.V m l
  · have u := h.diffuse i (FieldAt q.p) q.V 0 m l (by simpa) hv
    simpa [Test.hit,hv] using u
  rw [pr_false (fun _ x => hv x.1)]
  exact blur_nn hm l t

lemma conditional_tests (h : Sampler t f A) (hm : m ≤ n)
    (Q : Fin n → (Fin n → Ω) → Test n) (s : Finset (Fin n))
    (seen : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ∀ w x, Q i (Function.update w j x) = Q i w) :
    pr (fun w => ∀ i ∈ s, (Q i w).hit m l (f i (w i))) ≤ (blur n m l t)^s.card := by
  apply pr_many (fun i w => (Q i w).hit m l (f i (w i))) s (blur_nn hm l t)
  · intro i hi j hj lt w x hx
    rwa [seen i hi j hj lt.le,Function.update_of_ne lt.ne] at hx
  intro i hi w
  simp only [seen i hi i hi le_rfl w,Function.update_self]
  exact Test.chance _ h i hm

lemma sample_unchanged (f : Fin n → Ω → Fin n → ℤ) (w : Fin n → Ω) {i j : Fin n}
    (hi : i ≠ j) (x : Ω) : sample f (Function.update w j x) i = sample f w i := by
  ext; simp [sample,hi]

def shortTest (B : Matrix (Fin n) (Fin n) ℤ) (S R : Finset (Fin n)) (k : slots n) : Test n :=
  let p := candidates (bag B S R) (Fin.cast (by simp) k)
  ⟨p,screen (FieldAt p) B S R⟩

lemma shortTest_congr {B C : Matrix (Fin n) (Fin n) ℤ} {S R : Finset (Fin n)} {k : slots n}
    (eq : ∀ i ∈ R, B i = C i) : shortTest B S R k = shortTest C S R k := by
  have bi : bag B S R = bag C S R := by
    rw [bag,bag,image_congr (s:=R) (f:=B) (g:=C) eq]
  unfold shortTest screen
  rw [bi]
  simp only [rows_congr eq]

def shortEvent (f : Fin n → Ω → Fin n → ℤ) (P S R : Finset (Fin n)) (k : slots n)
    (w : Fin n → Ω) :=
  ∀ i ∈ P \ R, (shortTest (sample f w) S R k).hit S.card 1 (f i (w i))

lemma shortEvent_le (h : Sampler t f A) (P S R : Finset (Fin n)) (k : slots n) :
    pr (shortEvent f P S R k) ≤ (blur n S.card 1 t)^(P \ R).card := by
  apply conditional_tests h (by simpa using card_le_univ S)
    (fun _ w => shortTest (sample f w) S R k) (P \ R)
  intro _ _ j hj _ w x
  apply shortTest_congr
  intro i hi
  exact sample_unchanged _ _ (by rintro rfl; exact (mem_sdiff.mp hj).2 hi) _

lemma hidden_capture (P : Finset (Fin n)) (hl : 0 < L)
    (w : Fin n → Ω) (b : Binary (sample f w))
    (bad : ∃ S : Finset (Fin n), L ≤ S.card ∧ S.card < m ∧ ∃ p : Place,
      Hidden (FieldAt p) (sample f w) S P) :
    ∃ S : Finset (Fin n), L ≤ S.card ∧ S.card < m ∧
      ∃ R : Finset (Fin n), R.card ≤ S.card ∧ ∃ k : slots n, shortEvent f P S R k w := by
  obtain ⟨S,hs,ls,p,hp⟩ := bad
  obtain ⟨R,_,sz,q,⟨k,hk⟩,hidden,eq⟩ :=
    support_certificate b (card_pos.mp (hl.trans_le hs)) p hp
  let u : slots n := Fin.cast (by simp) k
  have hh : shortTest (sample f w) S R u = ⟨q,screen (FieldAt q) (sample f w) S P⟩ := by
    have e : candidates (bag (sample f w) S R) (Fin.cast (by simp) u) = q :=
      (congrArg _ (show Fin.cast (by simp) u = k by ext; rfl)).trans hk
    unfold shortTest
    rw [e]
    simp only [eq]
  refine ⟨S,hs,ls,R,sz,u,?_⟩
  intro i hi
  rw [hh]
  change Spread (screen (FieldAt q) (sample f w) S P) S.card 1 ∧
    vec (FieldAt q) (sample f w i) ∈ screen (FieldAt q) (sample f w) S P
  constructor
  · exact spread_one (card_le_card fun j hj => mem_outside.mpr (hidden j hj))
  exact screen_rows (mem_rows (mem_sdiff.mp hi).1)

lemma irregular_capture (h : Sampler t f A) (P : Finset (Fin n)) (hl : 0 < L)
    (w : Fin n → Ω) (bad : ¬ Regular (sample f w) P m L) :
    ∃ S : Finset (Fin n), L ≤ S.card ∧ S.card < m ∧
      ∃ R : Finset (Fin n), R.card ≤ S.card ∧ ∃ k : slots n, shortEvent f P S R k w := by
  exact hidden_capture P hl w (h.binary w) (small_witness bad)

end
end BD
