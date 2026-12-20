import Presentation.SlotRates

/-! Keep the lower-bound witness before elimination. Its size directly
supplies the parameter used by the upper construction. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

def Opportunity (k m M : ℕ) (L ε δ p : ℝ) :=
  quota (k+m) k ≤ (M:ℝ) * (5*ε)^m ∨ ∃ j, 0 < j ∧ j ≤ k ∧
    Window (5*ε) ((M:ℝ)*(5*ε)^m) p (quota (k+m) k)
      (extent k δ) (L * extent k δ) j (k-j+1)

lemma Window.inflate {w U a Z V b H X : ℝ}
    (v : Window w U b a H X j s)
    (u : 0 ≤ U) (t : 0 ≤ w) (g : 0 ≤ b) (h : 0 ≤ X)
    (y : w ≤ W) (f : U ≤ V) (z : b ≤ p) (e : H ≤ D) (l : X ≤ Z) :
    Window W V p a D Z j s := by
  obtain ⟨x,q,c,i,d⟩ := v
  have a₁ := t.trans y
  have a₂ := u.trans f
  have a₃ := g.trans z
  exact ⟨x,q,c.trans e,i.trans (mul_le_mul f (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y (by norm_num)) q.le) _)
    (by positivity) a₂),
    d.trans (mul_le_mul z (pow_le_pow_left₀ h l _) (by positivity) a₃)⟩

lemma RealCode.witness (C : RealCode (k+m) k M L) (h : RangeOK L ε δ) (b : p ≤ 1/2)
    (g : δ ≤ ε) (u : C.Reliable (meshN k L ε δ) ε δ p) :
    Opportunity k m M L ε δ p := by
  obtain ⟨A,z⟩ := C.discrete (h.scales k) u
  let N := meshN k L ε δ
  let w := width N (radius ε N)
  have f : 0 < w := width_pos _ _
  have y := width_control (h.resolution k) h.tolerance
  let U := loadRatio N (k+m) k (radius ε N) M
  have d : U ≤ (M:ℝ)*(5*ε)^m := by
    unfold U loadRatio
    rw [add_tsub_cancel_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.le y _) (by positivity)
  rcases le_or_gt (quota (k+m) k) U with t|t
  · exact Or.inl (t.trans d)
  obtain ⟨j,r,v,e⟩ := A.witness (Nat.le_add_right k m) (z.trans b) t
  exact Or.inr ⟨j,r,v,e.inflate (mul_nonneg (by positivity) (pow_nonneg f.le _)) f.le
    (by unfold fraction; positivity) (by positivity) y d z
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (h.extent k)) (h.samples k g)⟩

def levels (ε : ℝ) := ⌈1/ε⌉₊

lemma levels_bounds (u : 0 < ε) (b : ε ≤ 1) :
    0 < levels ε ∧ 1 ≤ levels ε * ε ∧ (levels ε:ℝ)*ε ≤ 2 := by
  have t : 1 ≤ (levels ε:ℝ)*ε := (div_le_iff₀ u).mp (Nat.le_ceil _)
  have g : (0:ℝ) < levels ε := pos_of_mul_pos_left (zero_lt_one.trans_le t) u.le
  refine ⟨by exact_mod_cast g,t,?_⟩
  have z := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 1/ε)) u
  rw [add_mul,div_mul_cancel₀ _ u.ne',one_mul] at z
  unfold levels
  linarith

end
end Presentation.Mesh
