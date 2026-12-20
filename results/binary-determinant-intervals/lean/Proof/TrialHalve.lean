import Proof.TrialStep
import Proof.Halving

/-! Composition through a single stage with fixed alphabet size. -/
namespace BD.Trial
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

variable {S : State} {k r i N : ℕ}

def repeatStep (E : Policy) (k : ℕ) (S : State) (i : ℕ) : Draw State :=
  Nat.rec (motive:=fun _ => Draw State) (Draw.pure S)
    (fun _ μ => μ.bind (step E k)) i

def Invariant (S : State) (k r N i : ℕ) (B : State) :=
  B.n = S.n + i*stepCost k ∧ B.A.det ≠ 0 ∧
  |S.A.det| ≤ (2:ℤ)^i * |B.A.det| ∧
  (∀ p : Nat.Primes, p.val ≤ alphabet k → defect B.A p ≤ r ∨ defect B.A p + i ≤ 4*r) ∧
  score (alphabet k) (base k r) B.A ≤
    2*(N:ℝ)^2*(base k r)^(2*r) + (N:ℝ)^2*(base k r)^(8*r-i)

lemma init (nz : S.A.det ≠ 0) (d : deficiency S.A (4*r)) (hk : 16 ≤ k)
    (hr : 2 ≤ r) (size : S.n ≤ N) : Invariant S k r N 0 S := by
  refine ⟨by simp,nz,by simp,fun p _ => Or.inr (by simpa using d p),?_⟩
  rw [Nat.sub_zero]
  have br := base_min hk hr
  have rp : 0 < base k r := by linarith
  exact (initial_score S.binary d size (by linarith) _).trans (le_add_of_nonneg_left (by positivity))

lemma advance {B D : State} (hk : 16 ≤ k) (hr : 2 ≤ r) (hi : i < 6*r)
    (size : S.n + (i+1)*stepCost k ≤ N) (a : Invariant S k r N i B)
    (b : Improved B k r D) : Invariant S k r N (i+1) D := by
  obtain ⟨c,_,dt,sm,sc⟩ := a
  obtain ⟨u,nD,det,red,scoreD⟩ := b
  have cs : D.n ≤ N := by rw [u,c,add_assoc,←Nat.succ_mul]; exact size
  refine ⟨by rw [u,c,Nat.succ_mul,add_assoc],nD,?_,?_,?_⟩
  · rw [pow_succ,mul_assoc]
    exact dt.trans (mul_le_mul_of_nonneg_left det (by positivity))
  · intro p hp
    rcases red p hp with h|h
    · exact Or.inl h
    rcases sm p hp with l|l
    · exact Or.inl (by omega)
    exact Or.inr (by omega)
  have br := base_min hk hr
  have rp : 0 < base k r := by linarith
  apply scoreD.trans
  apply le_trans _ (score_induction (sq_nonneg (N:ℝ)) br (r:=r) i (by omega))
  exact add_le_add (mul_le_mul_of_nonneg_right (bound_count D.binary cs _) (by positivity))
    (div_le_div_of_nonneg_right sc rp.le)

lemma all_steps (E : Policy) (nz : S.A.det ≠ 0) (d : deficiency S.A (4*r))
    (hk : 16 ≤ k) (hr : 2 ≤ r) (hi : i ≤ 6*r) (size : S.n+i*stepCost k ≤ N) :
    rate^(2*i) ≤ (repeatStep E k S i).prob (Invariant S k r N i) := by
  induction i with
  | zero =>
    simp only [zero_mul,add_zero] at size
    change rate^(2*0) ≤ (Draw.pure S).prob _
    rw [Draw.pure_prob,flag_of _ (init nz d hk hr size)]
    norm_num
  | succ i ih =>
    have x : S.n+i*stepCost k ≤ N := by rw [Nat.succ_mul] at size; omega
    change rate^(2*(i+1)) ≤ ((repeatStep E k S i).bind (step E k)).prob _
    rw [mul_add,mul_one,pow_add]
    apply Draw.bind_ge (ih (by omega) x) (pow_nonneg rate_pos.le _)
    intro B h
    exact (step_bound E h.2.1 hk hr).trans
      ((step E k B).mono (fun _ b => advance hk hr hi size h b))

def Halved (S : State) (k r : ℕ) (B : State) :=
  B.n = S.n + 6*r*stepCost k ∧ B.A.det ≠ 0 ∧
  |S.A.det| ≤ (2:ℤ)^(6*r)*|B.A.det| ∧ deficiency B.A (2*r)

lemma end_stage {B : State} (hk : 16 ≤ k) (hr : 2 ≤ r)
    (room : 3*(N:ℝ)^2 < (base k r)^(2*r)) (a : Invariant S k r N (6*r) B) :
    Halved S k r B := by
  obtain ⟨c,nB,dt,sm,sc⟩ := a
  refine ⟨c,nB,dt,?_⟩
  intro p
  by_contra! h
  have z : alphabet k < p.val := lt_of_not_ge (by
    intro e
    have := sm p e
    omega)
  have incl := (in_largeSet nB).mpr ⟨show 0 < defect B.A p by omega,z⟩
  have br := base_min hk hr
  have rp : 0 < base k r := by linarith
  have v : (base k r)^(4*r) ≤ score (alphabet k) (base k r) B.A :=
    le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ base k r)
      (show 4*r ≤ 2*defect B.A p by omega))
      (single_le_sum (f:=wt (base k r) B.A) (fun _ _ => wt_nn rp.le _ _) incl)
  rw [show 8*r-6*r = 2*r by omega] at sc
  rw [show 4*r = 2*r+2*r by omega,pow_add] at v
  have e := mul_lt_mul_of_pos_right room (by positivity : 0 < base k r ^ (2*r))
  linarith only [v,sc,e]

theorem halve_bound (E : Policy) (nz : S.A.det ≠ 0) (d : deficiency S.A (4*r))
    (hk : 16 ≤ k) (hr : 2 ≤ r) (size : S.n + (6*r) * stepCost k ≤ N)
    (room : 3*(N:ℝ)^2 < (base k r)^(2*r)) :
    rate^(2*(6*r)) ≤ (repeatStep E k S (6*r)).prob (Halved S k r) :=
  (all_steps E nz d hk hr le_rfl size).trans
    ((repeatStep E k S (6*r)).mono (fun _ => end_stage hk hr room))

end
end BD.Trial
