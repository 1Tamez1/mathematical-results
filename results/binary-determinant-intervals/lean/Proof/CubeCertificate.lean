import Proof.CubeSpace

/-! The exact rounded endpoint of the deterministic guarantee can be
specified using only natural arithmetic and a finite product. -/
namespace BD.Cube
open Real Finset

def factor (d l : ℕ) {k : ℕ} (S : Sets k) : ℕ :=
  if k ≤ 4*S.card then ((capacity S-window l)^d)^2 * d^d else 1

def squared (k d l : ℕ) : ℕ := ∏ S : Sets k, factor d l S

def certificate (k d l : ℕ) : ℕ :=
  Nat.sqrt ((squared k d l-1) / (2^(2^k-1))^2) + 1

noncomputable section
variable {k d l n bits z : ℕ}

lemma factor_eq (d l : ℕ) (S : Sets k) :
    (factor d l S:ℝ) = gain d l S ^ 2 := by
  unfold factor gain
  split
  · rw [mul_pow,signBound_sq]
    push_cast
    rfl
  simp

lemma squared_eq (k d l : ℕ) : (squared k d l:ℝ) = (∏ S : Sets k, gain d l S)^2 := by
  rw [squared,Nat.cast_prod,←prod_pow]
  exact prod_congr rfl fun S _ => factor_eq d l S

theorem certificate_le (h : Shape k d l) (a : ℕ) :
    certificate k d l ≤ a ↔ ∏ S : Sets k, gain d l S ≤ (2:ℝ)^(2^k-1)*a := by
  have p := prod_pos (s:=univ) (fun S _ => h.positive S)
  have hp : 0 < squared k d l := by
    rw [←Nat.cast_pos (α:=ℝ),squared_eq]
    exact sq_pos_of_pos p
  rw [certificate,←Nat.lt_iff_add_one_le,Nat.sqrt_lt,Nat.div_lt_iff_lt_mul (by positivity)]
  have t : squared k d l-1 < a*a*(2^(2^k-1))^2 ↔
      squared k d l ≤ a*a*(2^(2^k-1))^2 := by omega
  rw [t,←Nat.cast_le (α:=ℝ),squared_eq,←sq,mul_comm (a^2),←mul_pow]
  push_cast
  exact sq_le_sq₀ p.le (by positivity)

theorem certified (h : Shape k d l) (o : HadamardOrder d)
    (room : 2^k*(d+3+z)+5+4*bits ≤ n) (bank : 1+2^k*(d+3+z) ≤ 2^bits) :
    certificate k d l ≤ bStar n :=
  (certificate_le h _).mpr (product_interval (h.layers o z) (fun S => (h.positive S).le)
    (bits:=bits) (by rwa [Core.layer_card]) (by rwa [Core.layer_card]))

theorem certified_log_at {R : ℕ} (h : Shape k d l) (p : 0 < R) (rc : R+1 ≤ 2^l)
    (a : (k:ℝ)*(9/10:ℝ)^k ≤ 1/(R:ℝ)) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/(R:ℝ)) ≤
      (2:ℝ)^k * log 2 + log (certificate k d l:ℝ) := by
  apply (total_at a (h.log_gain_at p rc)).trans
  have p := prod_pos (s:=univ) (fun S _ => h.positive S)
  have f := (certificate_le h _).mp (le_refl _)
  have q : 0 < (certificate k d l:ℝ) := by unfold certificate; positivity
  have u := log_le_log p f
  rw [log_prod _ _ (fun S _ => (h.positive S).ne'),log_mul (by positivity) q.ne',log_pow] at u
  apply u.trans
  apply add_le_add_right _ _
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  exact_mod_cast Nat.sub_le (2^k) 1

theorem certified_log (h : Shape k d l) (a : Tail k) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/(k:ℝ)) ≤
      (2:ℝ)^k * log 2 + log (certificate k d l:ℝ) := by
  apply certified_log_at h h.outer (by have := h.card; omega)
  rw [le_div_iff₀ (by exact_mod_cast h.outer : (0:ℝ)<k)]
  unfold Tail at a
  linarith

theorem Layout.certified {r : ℕ} (b : Layout n k r) (s : Ready k) (p : 0 < d)
    (o : HadamardOrder d) (le : d+3 ≤ r) :
    certificate k d (depth k) ≤ bStar n := by
  apply Cube.certified (z:=r-(d+3)) (bits:=2*k) (b.shape s p (by omega)) o
  · rw [Nat.add_sub_of_le le]; exact b.room s
  rw [Nat.add_sub_of_le le]; exact b.bank s

end
end BD.Cube
