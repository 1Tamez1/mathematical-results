import Proof.Gap
import Proof.Near

/-! No absolute determinant immediately below a Hadamard maximum. -/
namespace BD
open Real Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {n q : ℕ} {A : Square n}

lemma binary_eq_sq (o : HadamardOrder (n+1)) :
    ((2:ℝ)^n * (M n:ℝ))^2 = ((n+1:ℕ):ℝ)^(n+1) := by
  have t := hadamard_attains o
  rw [sign_binary,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at t
  rw [t,signBound_sq]

lemma toSigns_sq (A : Square n) :
    ((toSigns A).det:ℝ)^2 = ((2:ℝ)^n * (A.det.natAbs:ℝ))^2 := by
  rw [←sq_abs,← Int.cast_abs,← Int.natCast_natAbs,toSigns_det,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]

lemma thin_gap {d m h : ℝ} (dm : d ≤ m) (p : 0 < m) (nn : 0 ≤ d)
    (close : (m-d)*h^2 ≤ 2*m) :
    (h^2-4)*m^2 < d^2*h^2 := by
  rcases dm.eq_or_lt with rfl|u
  · nlinarith
  have z := mul_le_mul_of_nonneg_right close (add_nonneg p.le nn)
  have w := mul_lt_mul_of_pos_left (show m+d < 2*m by linarith) (show 0 < 2*m by positivity)
  linarith only [z.trans_lt w]

theorem near_binary (o : HadamardOrder (n+1)) (ev : 2 ∣ n+1)
    (b : Binary A) (close : (M n - A.det.natAbs)*(n+1)^2 ≤ 2*M n) :
    OrthRows (toSigns A) (n+1) := by
  apply near_orthogonal (toSigns_sign b) (by simp [add_comm]) ev
  rw [←binary_eq_sq o,toSigns_sq]
  have c : ((M n:ℝ) - A.det.natAbs) * ((n+1:ℕ):ℝ)^2 ≤ 2*(M n:ℝ) := by
    rw [←Nat.cast_sub (le_M b)]
    exact_mod_cast close
  have z := thin_gap (by exact_mod_cast le_M b : (A.det.natAbs:ℝ) ≤ M n)
    (M_pos n) (Nat.cast_nonneg _) c
  linarith only [mul_lt_mul_of_pos_left z (show 0 < ((2:ℝ)^n)^2 by positivity)]

lemma near_max (o : HadamardOrder (n+1)) (ev : 2 ∣ n+1)
    (b : Binary A) (close : (M n - A.det.natAbs)*(n+1)^2 ≤ 2*M n) :
    A.det.natAbs = M n := by
  have z := (near_binary o ev b close).det_sq (by simp [add_comm])
  rw [toSigns_sq,←binary_eq_sq o] at z
  have d := (sq_eq_sq₀ (by positivity) (by positivity)).mp z
  exact_mod_cast mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0) d

theorem forbidden_band (o : HadamardOrder (n+1)) (ev : 2 ∣ n+1)
    (b : Binary A) (less : A.det.natAbs < M n) :
    2*M n < (M n - A.det.natAbs)*(n+1)^2 := by
  exact lt_of_not_ge (fun h => less.ne (near_max o ev b h))

theorem design_value (o : HadamardOrder (n+1)) (e : n+1 = 4*q) :
    M n = 2 * q^(2*q) := by
  have a : signMax (n+1) = (4*q)^(2*q) := by
    rw [← Nat.cast_inj (R:=ℝ),hadamard_attains o,signBound]
    rw [show ((n+1:ℕ):ℝ)/2 = (↑(2*q):ℝ) by rw [e]; push_cast; ring]
    rw [rpow_natCast,e,Nat.cast_pow]
  rw [sign_binary,mul_pow,show (4:ℕ)=2^2 by decide,←pow_mul,
    show 2*(2*q)=n+1 by omega,pow_succ,mul_assoc] at a
  exact Nat.eq_of_mul_eq_mul_left (by positivity) a

lemma design_large (o : HadamardOrder (n+1)) (e : n+1 = 4*q) (p : 2 ≤ q) :
    (n+1)^2 ≤ 2*M n ∧ n+1 < M n := by
  rw [design_value o e]
  have h : 4*q^2 ≤ q^(2*q) := by
    calc
      _ ≤ q^2 * q^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = q^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e]
  constructor <;> nlinarith

theorem missing_predecessor (o : HadamardOrder (n+1)) (e : n+1 = 4*q) (p : 2 ≤ q) :
    ¬DetValue n (M n-1) := by
  rintro ⟨A,b,h⟩
  have u := design_large o e p
  have v : A.det.natAbs = M n - 1 := by simp [h]
  have ev : 2 ∣ n+1 := ⟨2*q,by omega⟩
  have z := forbidden_band o ev b (by omega)
  rw [show M n - A.det.natAbs = 1 by omega,one_mul] at z
  omega

theorem b_missing (o : HadamardOrder (n+1)) (e : n+1 = 4*q) (p : 2 ≤ q) :
    b n + 2 ≤ M n := by
  have z := design_large o e p
  by_contra! h
  exact missing_predecessor o e p (b_spec (by omega) (by omega))

theorem no_thirty_one : ¬DetValue 7 31 := by
  have a : HadamardOrder (7+1) := (dyadic 3).hadamard
  have t := missing_predecessor a (q:=2) rfl (by decide)
  rwa [design_value a (q:=2) rfl] at t

end
end BD
