import Channel.MarkFamily
import Channel.Prices

/-! Sufficient margins, uniform in the channel parameters. A selector
with s common survivors can be used as soon as the tail fits in B^s. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n k m B M j s : ℕ} {δ L ε p D Z R N : ℝ}

def loss (k m j s : ℕ) :=
  (12:ℝ)^m * (22*rounding k (hurdle (k+m) j)*inflation m)^s

def fee (m j s : ℕ) (N L δ p : ℝ) :=
  N^m * (N*δ*exposure L p j)^s

lemma loss_pos (m s : ℕ) (u : 0 < j) (v : j ≤ k) : 0 < loss k m j s := by
  have a := zero_lt_one.trans_le (rounding_one (u.trans_le v)
    (hurdle_one (v.trans (Nat.le_add_right k m))))
  have g := inflation_pos m
  unfold loss
  positivity

lemma resolution (t : 0 < ε) (e : ε ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ 10 ≤ (n:ℝ)*ε ∧ (n:ℝ) ≤ 11*(1/ε) ∧ (n:ℝ)+1 ≤ 12*(1/ε) := by
  let n := ⌈10/ε⌉₊
  have a : (n:ℝ) < 10/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have f : 10 ≤ (n:ℝ)*ε := (div_le_iff₀ t).mp (Nat.le_ceil _)
  have g := (lt_div_iff₀ t).mp (show (n:ℝ)-1 < 10/ε by linarith)
  refine ⟨n,Nat.ceil_pos.mpr (by positivity),f,?_,?_⟩ <;>
    rw [mul_one_div,le_div_iff₀ t] <;> linarith

lemma tail_space (a : 0 < D) (b : 0 < R) (u : 0 < s)
    (q : ((n:ℝ)+1)^m*(2*D)^s ≤ R^s) :
    ∃ B : ℕ, 0 < B ∧ D*B ≤ R ∧ (n+1)^m ≤ B^s := by
  have y : D^s ≤ R^s := by
    refine le_trans ?_ q
    exact (pow_le_pow_left₀ a.le (show D ≤ 2*D by linarith) s).trans
      (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])))
  have g := (pow_le_pow_iff_left₀ a.le b.le u.ne').mp y
  obtain ⟨B,h,v,w⟩ := floor_base a g
  have e := q.trans (pow_le_pow_left₀ b.le w s)
  rw [mul_pow (2*D),mul_comm ((2*D)^s)] at e
  exact ⟨B,h,v,by exact_mod_cast le_of_mul_le_mul_right e (by positivity : 0 < (2*D)^s)⟩

lemma supply (k m j s : ℕ) (q : (n:ℝ)+1 ≤ 12*N) (z : 0 < N) (d : 0 < δ)
    (w : 0 < rounding k (hurdle (k+m) j)) (b : loss k m j s * fee m j s N L δ p ≤ 1) :
    ((n:ℝ)+1)^m * (2*rounding k (hurdle (k+m) j))^s ≤
      (1 / (11*N* (inflation m * δ)*exposure L p j))^s := by
  have i := inflation_pos m
  have g := exposure_pos L p j
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  let D := rounding k (hurdle (k+m) j)
  calc
    _ ≤ (12*N)^m * (2*D)^s * (11*N*(inflation m*δ)*exposure L p j)^s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q m) (by positivity))
        (by positivity)
    _ = loss k m j s * fee m j s N L δ p := by
      unfold D loss fee
      rw [show (22:ℝ) = 2*11 by norm_num]
      simp only [mul_pow]
      ring
    _ ≤ _ := b

theorem construct (T : Selector k j s M) (u : 0 < j) (v : j ≤ k) (h : 0 < s)
    (l : 1 ≤ L) (t : 0 < ε) (e : ε ≤ 1) (d : 0 < δ) (a : 0 < p) (b : p ≤ 1)
    (w : loss k m j s * fee m j s (1/ε) L δ p ≤ 1) :
    Shared (k+m) k L ε δ p M (seedCount (k+m) j p) := by
  obtain ⟨n,pn,fn,qn,yn⟩ := resolution t e
  have K := hurdle_one (v.trans (Nat.le_add_right k m))
  have g := zero_lt_one.trans_le (rounding_one (u.trans_le v) K)
  have z : 0 < 1/ε := by positivity
  have i := inflation_pos m
  have y := exposure_pos L p j
  let R := 1/(11*(1/ε)*(inflation m*δ)*exposure L p j)
  have r : 0 < R := by unfold R; positivity
  obtain ⟨B,pB,mB,cap⟩ := tail_space g r h (supply k m j s yn z d g w)
  have f : R*n*(inflation m*δ)*exposure L p j ≤ 1 := by
    calc
      _ ≤ R*(11*(1/ε))*(inflation m*δ)*exposure L p j := by gcongr
      _ = 1 := by unfold R; field_simp
  have c := (exposure_iff (zero_lt_one.trans_le l) a u (by positivity)).mp f
  obtain ⟨S,hS,A,W⟩ := spacing K a u l (by positivity) c.1 c.2
  have budget := valid_base (u.trans_le v) K pn hS pB (mul_pos i d) mB c.1 W
  exact slotted T d budget v h cap fn a b A

end
end Channel.Minimal
