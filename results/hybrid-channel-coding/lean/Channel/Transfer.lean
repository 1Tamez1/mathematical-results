import Channel.Certified
import Channel.Grid

/-! The exact test-law constant survives passage to Borel codes. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n r k m M P : ℕ} {L ε δ p D : ℝ}

def Bought (r k : ℕ) (L ε δ p D T : ℝ) :=
  ∃ A P : ℕ, Shared r k L ε δ p A P ∧ p*P ≤ D ∧ (A:ℝ) ≤ D*T

lemma buy_projection (b : Fixed k m D) (u : 0 < n) (y : 1 ≤ n*ε)
    (d : 0 < δ) (c : 1 ≤ L) (a : 0 ≤ p) (e : p ≤ 1) (g : flatCount n k m δ ≤ D*M) :
    Bought (k+m) k L ε δ p D M :=
  ⟨_,1,(projected k m d y u c).shared a,by simpa using e.trans b.one,g⟩

lemma funded_shared (b : Fixed k m D) (h : RangeOK L ε δ) (a : 0 ≤ p) (e : p ≤ 1)
    (z : 0 < n) (y : 1 ≤ n*ε) (q : n*ε ≤ 2) (u : δ ≤ ε) (t : 0 < M)
    (g : Funded n k m M L δ p) : Bought (k+m) k L ε δ p D M := by
  rcases g with r|⟨j,R,i,v,f,w,l,d,s⟩
  · apply buy_projection b z y h.positive h.slope a e
    have j : (period n δ:ℝ) ≤ 10 := by
      linarith [period_upper n h.positive.le,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n)]
    rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ]
    have z' := mul_le_mul (pow_le_pow_left₀ (by positivity) j k) r (by positivity) (by positivity)
    rw [← mul_assoc] at z'
    exact z'.trans (mul_le_mul_of_nonneg_right b.flat (by positivity))
  obtain ⟨A,P,c,E,H⟩ := certifiedAchievable m i v z y h.positive h.slope w e f l d
  exact ⟨A,P,c,E.trans (b.seeds j v),b.buy v t f s H⟩

theorem borel_transfer (C : RealCode (k+m) k M L) (h : RangeOK L ε δ)
    (t : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1/2)
    (g : C.Reliable (meshN k L ε δ) ε δ p) :
    Bought (k+m) k L ε δ p (comparison k m) M := by
  obtain ⟨z,y,q⟩ := levels_bounds h.tolerance t
  have b := fixed_comparison k m
  rcases le_total ε δ with d|d
  · apply buy_projection b z y h.positive h.slope a (by linarith)
    have f := h.tolerance
    have v := C.volume h g
    have w : 1 ≤ 2 * M * cellWeight k m ε δ := by unfold cellWeight; linarith
    have c := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (flatCount (levels ε) k m δ))
    have pp := mul_le_mul_of_nonneg_right (projection_price k m f t d q)
      (by positivity : 0 ≤ (2:ℝ)*M)
    linarith [mul_le_mul_of_nonneg_right b.large (Nat.cast_nonneg (α:=ℝ) M)]
  have f : 0 < M := Nat.zero_lt_of_lt (C.digital 0).isLt
  exact funded_shared b h a (by linarith) z y q d f
    ((C.witness h e d g).fund h.tolerance t q h.positive (zero_lt_one.trans_le h.slope))

theorem test_law_borel (C : RealCode (k+m) k M L) (h : RangeOK L ε δ)
    (t : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1/2)
    (g : C.Reliable (meshN k L ε δ) ε δ p) :
    ∃ A P : ℕ, Shared (k+m) k L ε δ p A P ∧ Worst (k+m) k L ε δ p A ∧
      p*P ≤ comparison k m ∧ (A:ℝ) ≤ comparison k m * M ∧
      (p = 0 → AllPoints (k+m) k L ε δ A) := by
  obtain ⟨A,P,v,y,b⟩ := borel_transfer C h t a e g
  exact ⟨A,P,v,v.worst,y,b,fun hp => v.all_of_small (by rw [hp,zero_mul]; norm_num)⟩

theorem Shared.test (n : ℕ) (v : Shared r k L ε δ p M P) :
    ∃ C : RealCode r k M L, Legal C ∧ C.Reliable n ε δ p := by
  obtain ⟨C,c⟩ := v.worst _ (grid_prior n r)
  exact ⟨C,c.1,c.grid_reliable⟩

end
end Channel
