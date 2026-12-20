import Proof.PowerScale

/-! A deterministic interval within a power-saving error of the
logarithmic Hadamard bound. The lower bound is for the explicit
integer certificate, without any maximizer as construction input. -/
namespace BD.Cube.Power
open Real Filter

def inner (n : ℕ) := Seq.nearest (width n-3)
def guaranteed (n : ℕ) := endpoint n (inner n)

noncomputable section

variable {n h k r d : ℕ} {C : ℝ}

lemma Plan.both (b : Plan n h k r) (p : 0 < d) (le : d+3 ≤ r) (pc : 0 < C)
    (a : (r:ℝ)-d ≤ 3+C*(r:ℝ)^((1:ℝ)/52)) :
    let Q := certificate k d (53*h)
    let K := 2^50*(16+2*C)
    (n:ℝ)/2*log n - n*log 2 - K*(n:ℝ)^((199:ℝ)/200) ≤ log (Q:ℝ) ∧
    log (H n) - log (Q:ℝ) ≤ K*(n:ℝ)^((199:ℝ)/200) := by
  let Q := certificate k d (53*h)
  have f := b.comparison p le pc a
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr b.n_pos
  have pk : (0:ℝ) < (16+2*C) := by positivity
  constructor
  · have g := convert_error (x:=(n:ℝ)/2*log n - n*log 2 - log (Q:ℝ)) pn pk b.relative
      (f.trans (mul_le_mul_of_nonneg_right (by linarith : 14+2*C ≤ 16+2*C) pn.le))
    change (n:ℝ)/2*log n - n*log 2 - _ ≤ log (Q:ℝ)
    linarith only [g]
  apply convert_error pn pk b.relative
  linarith only [f,b.hadamard_error]

lemma start_pos : 0 < start := pow_pos (by decide : 0 < (2:ℕ)) (10000*32)

theorem guaranteed_le (hn : start ≤ n) : guaranteed n ≤ bStar n := by
  have b := allocation (start_pos.trans_le hn) (threshold hn)
  have hr := b.wide
  obtain ⟨o,v,u⟩ := Seq.nearest_spec (show 0 < width n-3 by omega)
  unfold guaranteed endpoint inner
  exact b.certified v o (by omega)

theorem entry (hn : start ≤ n) (hd : d ≤ guaranteed n) : Entry n d := by
  have low (j : ℕ) (p : 1 ≤ j) : 2 ≤ (2:ℕ)^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) p
  have a : 2 ≤ n := (low (10000*32) (by decide)).trans hn
  exact realized_iff.mp (star_spec a (hd.trans (guaranteed_le hn)))

theorem constructive :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, start ≤ n →
      HadamardOrder (inner n) ∧ 0 < inner n ∧ inner n+3 ≤ width n ∧
        guaranteed n ≤ bStar n ∧
        (n:ℝ)/2*log n - n*log 2 - K*(n:ℝ)^((199:ℝ)/200) ≤ log (guaranteed n:ℝ) ∧
        log (H n) - log (guaranteed n:ℝ) ≤ K*(n:ℝ)^((199:ℝ)/200) := by
  obtain ⟨C,p,orders⟩ := Seq.nearest_dense 51 (by decide)
  rw [show ((51+1:ℕ):ℝ) = 52 by norm_num] at orders
  refine ⟨2^50*(16+2*C),by positivity,?_⟩
  intro n hn
  have b := allocation (start_pos.trans_le hn) (threshold hn)
  obtain ⟨o,v,u,h⟩ := b.near orders p
  exact ⟨o,v,u,guaranteed_le hn,b.both v u p h⟩

theorem certified :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, start ≤ n →
      ∃ d : ℕ, HadamardOrder d ∧ 0 < d ∧ d+3 ≤ width n ∧
        endpoint n d ≤ bStar n ∧
        (n:ℝ)/2*log n - n*log 2 - K*(n:ℝ)^((199:ℝ)/200) ≤ log (endpoint n d:ℝ) ∧
        log (H n) - log (endpoint n d:ℝ) ≤ K*(n:ℝ)^((199:ℝ)/200) := by
  obtain ⟨K,p,h⟩ := constructive
  exact ⟨K,p,fun n hn => ⟨inner n,h n hn⟩⟩

theorem deterministic_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, start ≤ n →
      (n:ℝ)/2*log n - n*log 2 - K*(n:ℝ)^((199:ℝ)/200) ≤ log (bStar n) ∧
      log (H n) - log (bStar n) ≤ K*(n:ℝ)^((199:ℝ)/200) := by
  obtain ⟨K,p,h⟩ := certified
  refine ⟨K,p,?_⟩
  intro n hn
  obtain ⟨d,_,_,_,le,l,g⟩ := h n hn
  have t := log_le_log (by unfold endpoint certificate; positivity : (0:ℝ)<endpoint n d)
    (by exact_mod_cast le : (endpoint n d:ℝ) ≤ bStar n)
  exact ⟨l.trans t,(sub_le_sub_left t _).trans g⟩

theorem deterministic_hadamard :
    (fun n : ℕ => log (H n) - log (bStar n)) =O[atTop]
      (fun n => (n:ℝ)^((199:ℝ)/200)) := by
  obtain ⟨K,_,h⟩ := deterministic_bound
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [eventually_ge_atTop start,eventually_ge_atTop 2] with n hn lo
  have e := (bStar_le_b n).trans (b_le_M n)
  have l := log_le_log (star_pos lo) ((show (bStar n:ℝ) ≤ M n by exact_mod_cast e).trans
    (binary_upper n))
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg
    (by positivity : 0 ≤ (n:ℝ)^((199:ℝ)/200))]
  exact (h n hn).2

end
end BD.Cube.Power
