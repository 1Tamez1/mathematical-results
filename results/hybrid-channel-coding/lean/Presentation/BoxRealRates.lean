import Presentation.BoxResolution

/-! The sharp positive-noise regimes for real encoders, in polynomial
form. A single explicit uniform law forces all the inequalities. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

lemma Regimes.weaken {w U T Z v V q J K : ℝ} (h : Regimes w U p a T Z k)
    (hw : 0 ≤ w) (hu : 0 ≤ U) (hp : 0 ≤ p) (ht : 0 ≤ T) (hz : 0 ≤ Z)
    (bw : w ≤ v) (bu : U ≤ V) (bp : p ≤ q) (bt : T ≤ J) (bz : Z ≤ K) :
    Regimes v V q a J K k := by
  rcases h with t|⟨j,u,l,t,s⟩
  · exact Or.inl (t.trans bu)
  have := hw.trans bw
  have := hu.trans bu
  have := hp.trans bp
  have y := mul_le_mul_of_nonneg_left bw (by norm_num : (0:ℝ) ≤ 2)
  exact Or.inr ⟨j,u,l,
    t.trans (mul_le_mul bu (pow_le_pow_left₀ (by positivity)
      (mul_le_mul y bt ht (by positivity)) _) (by positivity) (by positivity)),
    s.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hu bu _) (pow_le_pow_left₀ hp bp _)
      (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) (mul_le_mul y bz hz (by positivity)) _)
      (by positivity) (by positivity))⟩

variable (C : RealCode r k M L)

theorem RealCode.rates (h : RangeOK L ε δ) (b : p ≤ 1/2) (t : k ≤ r)
    (g : δ ≤ ε) (u : C.Reliable (meshN k L ε δ) ε δ p) :
    Regimes (5*ε) (M * (5*ε)^(r-k)) p (quota r k)
      (extent k δ) (L * extent k δ) k := by
  obtain ⟨A,z⟩ := C.discrete (h.scales k) u
  have y := width_control (h.resolution k) h.tolerance
  have w := width_pos (meshN k L ε δ) (radius ε (meshN k L ε δ))
  exact (A.rates t (z.trans b)).weaken w.le (by unfold loadRatio; positivity)
    (by unfold fraction; positivity) (by positivity) (by positivity)
    y (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.le y _) (by positivity)) z
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (h.extent k)) (h.samples k g)

theorem RealCode.perfect (h : RangeOK L ε δ) (t : k ≤ r)
    (g : δ ≤ ε) (u : C.Reliable (meshN k L ε δ) ε δ 0) :
    quota r k ≤ M * (5*ε)^(r-k) :=
  (C.rates h (by norm_num) t g u).perfect (quota_pos r k)

end
end Presentation.Mesh
