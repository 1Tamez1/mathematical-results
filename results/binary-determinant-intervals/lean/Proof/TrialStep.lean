import Proof.Draw
import Proof.Step

/-! A sampled weighted enlargement, valid for every fixed choice of
binary coding with the Schur-complement guarantees. -/
namespace BD.Trial
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

structure State where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  A : Matrix X X ℤ
  binary : Binary A

attribute [instance] State.fin State.dec

def State.n (S : State) := Fintype.card S.X
abbrev Line (S : State) (k : ℕ) := S.X → Fin (alphabet k)

def Valid (S : State) (k : ℕ) (x y : Line S k) (B : State) :=
  B.n = S.n + stepCost k ∧ |S.A.det| ≤ 2*|B.A.det| ∧
  ∃ z : ℤ, Bit z ∧ B.A.det = (adjoin S.A (unpack x) (unpack y) z).det ∧
    ∀ p, defect B.A p ≤ defect (adjoin S.A (unpack x) (unpack y) z) p

theorem legal (S : State) (k : ℕ) (x y : Line S k) : ∃ B, Valid S k x y B := by
  obtain ⟨z,hz,e⟩ := choose_corner S.A (unpack x) (unpack y)
  obtain ⟨Y,fy,dy,B,sz,bb,hb,hp⟩ := code_square
    (adjoin_border S.binary (box_entry_bound x) (box_entry_bound y) hz)
  refine ⟨⟨Y,B,bb⟩,?_,?_,z,hz,hb,hp⟩
  · change Fintype.card Y = Fintype.card S.X + stepCost k
    rw [sz,card_singleton,Fintype.card_sum,Fintype.card_unit,stepCost]
    omega
  change _ ≤ 2*|B.det|
  rwa [hb]

structure Policy where
  code : ∀ (S : State) (k : ℕ), Line S k → Line S k → State
  ok : ∀ S k x y, Valid S k x y (code S k x y)

def schur : Policy where
  code S k x y := Classical.choose (legal S k x y)
  ok S k x y := Classical.choose_spec (legal S k x y)

def step (E : Policy) (k : ℕ) (S : State) : Draw State :=
  (Draw.sample (id : Line S k → Line S k)).bind fun x =>
    Draw.sample fun y => E.code S k x y

def Improved (S : State) (k r : ℕ) (B : State) :=
  B.n = S.n + stepCost k ∧ B.A.det ≠ 0 ∧ |S.A.det| ≤ 2*|B.A.det| ∧
  (∀ p : Nat.Primes, p.val ≤ alphabet k → defect B.A p ≤ r ∨ defect B.A p + 1 ≤ defect S.A p) ∧
  score (alphabet k) (base k r) B.A ≤
    (largeSet (alphabet k) B.A).card * (base k r)^(2*r) + score (alphabet k) (base k r) S.A / base k r

def Pass (S : State) (k r : ℕ) (V : Spaces S.X) (x : Line S k) : Prop :=
  (∀ p : Nat.Primes, p.val ≤ alphabet k → ¬miss V (defect S.A) r (unpack x) p) ∧
  bill V (defect S.A) r (largeSet (alphabet k) S.A) (wt (base k r) S.A) (unpack x)
    ≤ 16 * (score (alphabet k) (base k r) S.A / (base k r)^4)

variable {S : State} {k r : ℕ}

lemma passing (S : State) (hk : 16 ≤ k) (hr : 2 ≤ r) (V : Spaces S.X)
    (dim : ∀ p, finrank (PF p) (V p) + defect S.A p ≤ Fintype.card S.X) :
    1/16 ≤ pr (Pass S k r V) :=
  select_frequency _ _ dim (alphabet_min hk) hr (alphabet_pow k r)
    (largeSet (alphabet k) S.A) (fun _ h => (mem_filter.mp h).2)
    (wt (base k r) S.A) (fun _ => wt_nn (by unfold base; positivity) _ _)

lemma improves (E : Policy) (nz : S.A.det ≠ 0) (hk : 16 ≤ k) (hr : 2 ≤ r)
    {x y : Line S k} (a : Pass S k r (rowTests S.A) x) (b : Pass S k r (rowTests S.Aᵀ) y) :
    Improved S k r (E.code S k x y) := by
  let B := E.code S k x y
  obtain ⟨size,det,z,_,_,rank⟩ := E.ok S k x y
  have up (p : Nat.Primes) := (rank p).trans (defect_adjoin S.A (unpack x) (unpack y) z p)
  have down (p : Nat.Primes) (hd : r ≤ defect S.A p)
      (u : ¬ miss (rowTests S.A) (defect S.A) r (unpack x) p)
      (v : ¬ miss (rowTests S.Aᵀ) (defect S.A) r (unpack y) p) :
      defect B.A p + 1 ≤ defect S.A p :=
    (Nat.add_le_add_right (rank p) 1).trans
      (defect_adjoin_two S.A (unpack x) (unpack y) z p (fun e => u ⟨hd,e⟩) (fun e => v ⟨hd,e⟩))
  refine ⟨size,?_,det,?_,score_step nz hr (base_min hk hr) up down a.2 b.2⟩
  · intro h
    rw [h,abs_zero,mul_zero] at det
    exact nz (abs_nonpos_iff.mp det)
  intro p hp
  rcases lt_or_ge (defect S.A p) r with h|h
  · exact Or.inl ((up p).trans h)
  exact Or.inr (down p h (a.1 p hp) (b.1 p hp))

def rate : ℝ := 1/16

lemma rate_pos : 0 < rate := by norm_num [rate]
lemma rate_le : rate ≤ 1 := by norm_num [rate]

theorem step_bound (E : Policy) (nz : S.A.det ≠ 0) (hk : 16 ≤ k) (hr : 2 ≤ r) :
    rate^2 ≤ (step E k S).prob (Improved S k r) := by
  have row : rate ≤ (Draw.sample (id : Line S k → Line S k)).prob
      (Pass S k r (rowTests S.A)) := by
    rw [Draw.sample_prob]
    exact passing S hk hr _ (dim_rowTests _)
  have col : rate ≤ pr (Pass S k r (rowTests S.Aᵀ)) := by
    apply passing S hk hr
    intro p
    rw [←defect_transpose S.A p]
    exact dim_rowTests _ p
  rw [sq,step]
  apply Draw.bind_ge row rate_pos.le
  intro x hx
  rw [Draw.sample_prob]
  exact col.trans (pr_mono fun _ hy => improves E nz hk hr hx hy)

end
end BD.Trial
