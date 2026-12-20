import Proof.TrialRefresh
import Proof.TrialReduction
import Proof.TrialFrame
import Proof.Interval

/-! The acceptance predicate uses no modular-rank test. All outputs
passing the final test give the claimed interval. -/
namespace BD.Trial
open Finset Matrix Real Presentation.DetRange
open scoped Classical
noncomputable section

variable {n t : ℕ} {A : Square n} {R : Report} {S : State}

def Accept (A : Square n) (t : ℕ) (R : Report) :=
  R.n ≤ n+8320*t+5 ∧ R.Ready (16*t) 3 ∧ |A.det| ≤ (2:ℤ)^(30*t)*|R.A.det|

theorem sound (h : Scale n t) (ok : Accept A t R) {D : ℕ} (u : D ≤ A.det.natAbs) :
    Realized (n+9300*t) D := by
  obtain ⟨len,⟨ce,_,unit,bd,prim,nC⟩,dt⟩ := ok
  have large := h.large
  have tall := h.tall
  have len' : Fintype.card R.X ≤ n+8320*t+5 := len
  have given : (D:ℤ) ≤ |A.det| := by rw [← Int.natCast_natAbs]; exact_mod_cast u
  have pr := primitive_iff_completion.mp (primitive_iff_gcd.mpr prim)
  have endpt : (D:ℤ) ≤ 2^(30*t) * |(R.A.updateRow R.s (pick R.s)).det| := by
    rw [← unit,updateRow_eq_self]
    exact given.trans dt
  have nc : (R.A.updateRow R.s (pick R.s)).det ≠ 0 := by
    rw [← unit,updateRow_eq_self]; exact nC
  have reduced := scaled_primitive_interval (s:=R.s) (j:=R.s) (A:=R.A) (D:=D)
    (W:=(2:ℤ)^(30*t)) (B:=(2:ℤ)^(16*t)) (R:=R.E) (C:=R.E) (k:=40*t)
    (one_le_pow₀ (by decide)) pr (fun i _ j => bd.bound i j) (by positivity)
    (fun i j _ hi hj => bd.bits i j hi hj) (h.bank_room (by omega)) nc endpt
  rw [ce] at reduced
  exact reduced.pad (by omega)

def finish (t : ℕ) (S : State) : Draw Report := frame (2^(16*t)) 3 S.A

lemma finish_bound {B : State} (h : Scale n t) (u : Initial A t S)
    (v : Reduced S (8320*t) (24*t) B) :
    rate^8 ≤ (finish t B).prob (Accept A t) := by
  obtain ⟨eq,_,_,det⟩ := u
  obtain ⟨size,nB,dt,d⟩ := v
  have large := h.large
  have tall := h.tall
  have room : Fintype.card B.X + (3+2) ≤ 2*n := by
    change B.n + (3+2) ≤ 2*n; omega
  have ht : 65536 ≤ (2:ℕ)^(16*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ 16*t by omega)
  apply (frame_bound (d:=3) B.binary nB d ht rfl (h.border_room room)).trans
  apply Draw.mono
  rintro R ⟨c,r,a⟩
  change R.n = B.n+(3+2) at c
  refine ⟨by omega,r,det.trans ?_⟩
  have f := dt.trans (mul_le_mul_of_nonneg_left a (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left f (by positivity))
  rw [← mul_assoc,← pow_add,show 6*t+24*t = 30*t by omega]

lemma stages_bound (E : Policy) (h : Scale n t) (u : Initial A t S) :
    rate^(48*t+8) ≤ ((reduce E t S).bind (finish t)).prob (Accept A t) := by
  rw [pow_add]
  apply Draw.bind_ge (reduce_bound E h u.2.1 u.2.2.1 u.1) (pow_nonneg rate_pos.le _)
  exact fun _ v => finish_bound h u v

variable [NeZero n]

def run (E : Policy) (b : Binary A) (t : ℕ) : Draw Report :=
  (perturbation b t).bind fun S => (reduce E t S).bind (finish t)

theorem run_bound (E : Policy) (h : Scale n t) (b : Binary A) (e : A.det.natAbs = M n) :
    exp (-2*t)/2 * rate^(48*t+8) ≤ (run E b t).prob (Accept A t) := by
  obtain ⟨pos,maxi⟩ := maxi_vol e
  apply Draw.bind_ge (perturbation_bound h b pos maxi) (pow_nonneg rate_pos.le _)
  exact fun _ v => stages_bound E h v

end
end BD.Trial
