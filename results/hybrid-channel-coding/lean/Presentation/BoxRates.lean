import Presentation.BoxRegime

/-! Eliminate all auxiliary scales. This is the finite converse for
every number of coordinates and every failure fraction at most one half. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d e i j M B : ℕ} {R : ℕ → ℕ} {a : ℝ}

variable {w U p Z T : ℝ} {s : ℕ}

lemma Window.eliminate (h : Window w U p a T Z j s) (hw : 0 ≤ w) (hu : 0 ≤ U)
    (ha : 0 ≤ a) : a ≤ U * (2*w*T)^s ∧
    a^(j+s) ≤ U^j * p^s * (2*w*Z)^(j*s) := by
  obtain ⟨x,g,l,b,c⟩ := h
  refine ⟨b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left l (by positivity)) s) hu),?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos g (j*s))
  calc
    _ = a^j * (a * x^j)^s := by rw [pow_add,mul_pow,← pow_mul,mul_assoc]
    _ ≤ (U * (2*w*x)^s)^j * (p * Z^j)^s :=
      mul_le_mul (pow_le_pow_left₀ ha b _) (pow_le_pow_left₀ (by positivity) c _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow p,← pow_mul,← pow_mul,Nat.mul_comm s j,mul_pow (2*w) x,
        mul_pow (2*w) Z]
      ring

def Regimes (w U p a T Z : ℝ) (k : ℕ) :=
  a ≤ U ∨ ∃ j, 0 < j ∧ j ≤ k ∧
    a ≤ U * (2*w*T)^(k-j+1) ∧
    a^(k+1) ≤ U^j * p^(k-j+1) * (2*w*Z)^(j*(k-j+1))

variable (A : Encoder n r m k d M)

theorem Encoder.rates (h : k ≤ r) (b : fraction n r A.bad.card ≤ 1/2) :
    Regimes (width n d) (loadRatio n r k d M) (fraction n r A.bad.card)
      (quota r k) m (n+1:ℕ) k := by
  rcases le_or_gt (quota r k) (loadRatio n r k d M) with c|c
  · exact Or.inl c
  obtain ⟨l,u,v,y⟩ := A.witness h b c
  have t := A.slack c
  have z := y.eliminate t.wp.le t.up.le (quota_pos r k).le
  rw [show l + (k-l+1) = k+1 by omega] at z
  exact Or.inr ⟨l,u,v,z⟩

lemma Regimes.perfect (h : Regimes w U 0 a T Z k) (ha : 0 < a) : a ≤ U := by
  rcases h with c|⟨j,_,_,_,v⟩
  · exact c
  rw [zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul] at v
  exact ((pow_pos ha _).not_ge v).elim

theorem Encoder.perfect (h : k ≤ r) (b : A.bad = ∅) :
    quota r k ≤ loadRatio n r k d M := by
  have t : fraction n r A.bad.card = 0 := by simp [fraction,b]
  have z := A.rates h (by rw [t]; norm_num)
  rw [t] at z
  exact z.perfect (quota_pos _ _)

end
end Presentation.Mesh
