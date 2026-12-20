import Proof.Score

/-! One step of the border construction, including immediate binary
coding. Every determinant and every defect refers to an actual square. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {B : Matrix Y Y ℤ} {k r : ℕ}

def alphabet (k : ℕ) := 2^(4*k)
def base (k r : ℕ) := (2:ℝ)^(k*r)
def stepCost (k : ℕ) := 5 + 16*k

instance (k : ℕ) : NeZero (alphabet k) := ⟨by unfold alphabet; positivity⟩

lemma alphabet_min (hk : 16 ≤ k) : 65536 ≤ alphabet k :=
  Nat.pow_le_pow_right (i:=16) (by decide : 0 < 2) (show 16 ≤ 4*k by omega)

lemma base_min (hk : 16 ≤ k) (hr : 2 ≤ r) : 64 ≤ base k r := by
  calc
    (64:ℝ) = 2^6 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by nlinarith)

lemma alphabet_pow (k r : ℕ) : (alphabet k:ℝ)^r = (base k r)^4 := by
  unfold base alphabet
  push_cast
  rw [← pow_mul,← pow_mul,show 4*k*r = k*r*4 by ring]

lemma adjoin_border (b : Binary A) {x y : X → ℤ} {a : ℤ}
    (hx : ∀ i, |x i| ≤ alphabet k) (hy : ∀ i, |y i| ≤ alphabet k) (ha : Bit a) :
    Border (adjoin A x y a) {Sum.inr ()} {Sum.inr ()} (4*k) := by
  constructor
  · rintro (i|i) (j|j)
    · exact digit_bound (b i j) _
    · change |y i| ≤ _
      simpa only [alphabet,Nat.cast_pow,Nat.cast_ofNat] using hy i
    · change |x j| ≤ _
      simpa only [alphabet,Nat.cast_pow,Nat.cast_ofNat] using hx j
    exact digit_bound ha _
  rintro (i|i) (j|j) hi hj
  · exact b i j
  · exact (hj (by simp)).elim
  · exact (hi (by simp)).elim
  exact (hi (by simp)).elim

def rowTests (A : Matrix X X ℤ) : Spaces X := fun p => rspace (PF p) A

lemma dim_rowTests (A : Matrix X X ℤ) (p : Nat.Primes) :
    finrank (PF p) (rowTests A p) + defect A p ≤ Fintype.card X := by
  rw [rowTests,rdim,defect]
  have := (over (PF p) A).rank_le_card_width
  omega

def smallDef (T d : ℕ) (A : Matrix X X ℤ) :=
  ∀ p : Nat.Primes, p.val ≤ T → defect A p ≤ d

theorem single_step (b : Binary A) (nz : A.det ≠ 0) (hk : 16 ≤ k) (hr : 2 ≤ r) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y = Fintype.card X + stepCost k ∧ Binary B ∧ B.det ≠ 0 ∧
      |A.det| ≤ 2*|B.det| ∧
      (∀ p : Nat.Primes, p.val ≤ alphabet k → defect B p ≤ r ∨ defect B p + 1 ≤ defect A p) ∧
      score (alphabet k) (base k r) B ≤
        (largeSet (alphabet k) B).card * (base k r)^(2*r) + score (alphabet k) (base k r) A / base k r := by
  let T := alphabet k
  let R := base k r
  let S := largeSet T A
  have ht := alphabet_min hk
  have hR : 64 ≤ R := base_min hk hr
  have hS : ∀ p ∈ S, T < p.val := fun _ h => (mem_filter.mp h).2
  have hw : ∀ p, 0 ≤ wt R A p := wt_nn (by linarith) _
  obtain ⟨x,hx,sx,cx⟩ := select_vector _ _ (dim_rowTests A) ht hr (alphabet_pow k r) S hS _ hw
  have dm (p : Nat.Primes) :
      finrank (PF p) (rowTests Aᵀ p) + defect A p ≤ Fintype.card X := by
    rw [← defect_transpose A p]
    exact dim_rowTests _ p
  obtain ⟨y,hy,sy,cy⟩ := select_vector _ _ dm ht hr (alphabet_pow k r) S hS _ hw
  obtain ⟨a,ha,det⟩ := choose_corner A x y
  obtain ⟨Y,_,_,B,c,bb,de,rank⟩ := code_square (adjoin_border b hx hy ha)
  have size : Fintype.card Y = Fintype.card X + stepCost k := by
    rw [c,card_singleton,Fintype.card_sum,Fintype.card_unit,stepCost]
    omega
  rw [← de] at det
  have up (p : Nat.Primes) := (rank p).trans (defect_adjoin A x y a p)
  have down (p : Nat.Primes) (hd : r ≤ defect A p)
      (u : ¬ miss (rowTests A) (defect A) r x p) (v : ¬ miss (rowTests Aᵀ) (defect A) r y p) :
      defect B p + 1 ≤ defect A p :=
    (Nat.add_le_add_right (rank p) 1).trans
      (defect_adjoin_two A x y a p (fun e => u ⟨hd,e⟩) (fun e => v ⟨hd,e⟩))
  refine ⟨Y,inferInstance,inferInstance,B,size,bb,?_,det,?_,
    score_step nz hr hR up down cx cy⟩
  · intro h
    rw [h,abs_zero,mul_zero] at det
    exact nz (abs_nonpos_iff.mp det)
  intro p hp
  rcases lt_or_ge (defect A p) r with h|h
  · exact Or.inl ((up p).trans h)
  exact Or.inr (down p h (sx p hp) (sy p hp))

end
end BD
