import Proof.TrialColumns
import Proof.TrialRows

/-! A sampled integer border with a reserved placeholder. Success is
stated using the actual gcd of the signed maximal minors. -/
namespace BD.Trial
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

structure Report where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  A : Matrix X X ℤ
  s : X
  E : Finset X

attribute [instance] Report.fin Report.dec

def Report.n (R : Report) := Fintype.card R.X

def Report.Ready (R : Report) (k d : ℕ) :=
  R.E.card = d+2 ∧ R.s ∈ R.E ∧ R.A R.s = pick R.s ∧
  Border R.A R.E R.E k ∧ minorGcd R.A R.s = 1 ∧ R.A.det ≠ 0

def marked {X : Type} [Fintype X] [DecidableEq X] (s : X) (F : Finset X)
    (M : Matrix X X ℤ) : Report := ⟨X,M,s,F⟩

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {T k d : ℕ} [NeZero T]

def Across (A : Matrix X X ℤ) (k d : ℕ) (R : Report) :=
  R.n = Fintype.card X+(d+2) ∧ R.Ready k d ∧ |A.det| ≤ |R.A.det|

def bottom (T : ℕ) [NeZero T] (A : Matrix X X ℤ) (s : X ⊕ Y) (C : Matrix X Y ℤ) :
    Draw Report :=
  let E := botSet X Y
  (lines T (E.erase s).toList (start A C)).map (marked s E)

lemma bottom_bound (b : Binary A) (nz : A.det ≠ 0) (ht : 65536 ≤ T) (e : T = 2^k)
    (size : 64*((Fintype.card X+(d+2)+k)*(Fintype.card X+(d+2))) ≤ T)
    (c : Fintype.card Y = d+2) (s : X ⊕ Y) (hs : s ∈ botSet X Y)
    (C : Matrix X Y ℤ) (hc : ∀ i j, |C i j| ≤ T) (prim : PrimRows (start A C) (topSet X Y)) :
    rate^(d+1) ≤ (bottom T A s C).prob (Across A k d) := by
  let Z := X ⊕ Y
  let E := botSet X Y
  let P := topSet X Y
  have cz : Fintype.card Z = Fintype.card X+(d+2) := by simp [Z,c]
  have ce : E.card = d+2 := (bot_size.trans c)
  have dis (i) (hi : i ∈ E) : i ∉ P := by
    rcases i with i|i
    · exact (bot_left _ hi).elim
    exact top_right _
  have ok : ∀ i j, |start A C i j| ≤ (2:ℤ)^k := by
    rintro (i|i) (j|j)
    · exact digit_bound (b _ _) k
    · exact (hc i j).trans (by exact_mod_cast e.le)
    · exact digit_bound zero_bit k
    exact digit_bound (binary_one _ _) k
  have big : 64*((Fintype.card Z+k)*Fintype.card Z) ≤ T := by rw [cz]; exact size
  have n0 : (start A C).det ≠ 0 := by rw [start_det]; exact nz
  have q := fill_bound prim n0 ok e ht big (E.erase s)
    (notMem_erase _ _) (dis _ hs) (start_bot C _ hs)
    (fun i hi => start_bot _ _ (mem_erase.mp hi).2) (fun i hi => dis i (mem_erase.mp hi).2)
  rw [card_erase_of_mem hs,ce,show d+2-1 = d+1 by omega] at q
  rw [bottom,Draw.map_prob]
  apply q.trans
  apply Draw.mono
  rintro B ⟨hB,bnz,det,hbd,same⟩
  have ee : P ∪ E.erase s = univ.erase s := by
    ext i
    rcases i with i|i
    · have ne : Sum.inl i ≠ s := fun v => bot_left _ (v.symm ▸ hs)
      simp [P,E,ne]
    simp [P,E]
  change PrimRows B (P ∪ E.erase s) at hB
  rw [ee] at hB
  rw [start_det] at det
  refine ⟨cz,⟨ce,hs,(same s (notMem_erase _ _)).trans (start_bot _ _ hs),
    ⟨hbd,?_⟩,primitive_iff_gcd.mp hB,bnz⟩,det⟩
  change ∀ i j, i ∉ E → j ∉ E → Bit (B i j)
  intro i j hi hj
  rw [same i (fun he => hi (mem_erase.mp he).2)]
  rcases i with i|i <;> rcases j with j|j
  · exact b i j
  · exact (hj (bot_right _)).elim
  · exact (hi (bot_right _)).elim
  exact (hi (bot_right _)).elim

lemma reserved (X : Type) (T : ℕ) [Fintype X] [DecidableEq X] [NeZero T] (d : ℕ) :
    (botSet X (columns X T d).Y).Nonempty :=
  card_pos.mp (by rw [bot_size,col_size]; omega)

def frame (T : ℕ) [NeZero T] (d : ℕ) (A : Matrix X X ℤ) : Draw Report :=
  (columns X T d).trial.bind (bottom T A (Classical.choose (reserved X T d)))

theorem frame_bound (b : Binary A) (nz : A.det ≠ 0) (deficit : deficiency A (d+1))
    (ht : 65536 ≤ T) (e : T = 2^k)
    (size : 64*((Fintype.card X+(d+2)+k)*(Fintype.card X+(d+2))) ≤ T) :
    rate^((d+1)+(d+1)) ≤ (frame T d A).prob (Across A k d) := by
  have sm : 64*(Fintype.card X * Fintype.card X) ≤ T :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) size
  have first := columns_bound b nz deficit ht sm
  rw [pow_add,frame]
  apply Draw.bind_ge first (pow_nonneg rate_pos.le _)
  rintro C ⟨hc,pr⟩
  exact bottom_bound b nz ht e size (col_size _ _ _) _
    (Classical.choose_spec (reserved X T d)) C hc pr

end
end BD.Trial
