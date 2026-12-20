import Presentation.BoxPartition

/-! All lower bounds for the same finite test law, including volume
and sensitivity when there are more analog channels than source coordinates. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

lemma RangeOK.coincident {x y : Vector r} (h : RangeOK L ε δ) (u : Cube x) (v : Cube y)
    (e : digitize (bins 0 δ) u = digitize (bins 0 δ) v) : Within δ x y :=
  digit_near u v (by rw [e]; exact Close.self (0+0) _)
    (h.scales 0).fine (h.scales 0).pos

lemma RangeOK.count (h : RangeOK L ε δ) (r : ℕ) :
    (Fintype.card (Point (bins 0 δ) r) : ℝ) ≤ (3 / δ)^r := by
  rw [point_count,Nat.cast_pow,Nat.cast_succ]
  apply pow_le_pow_left₀ (by positivity)
  simpa [Mesh.extent] using h.extent 0

lemma RangeOK.rescaled (h : RangeOK L ε δ) : RangeOK L ε (δ / L) := by
  have t := h.positive
  have v := h.slope
  have a : 0 < L := by linarith
  exact ⟨v,h.tolerance,by positivity,(div_le_iff₀ a).mpr (by linarith [h.noise])⟩

variable (C : RealCode r k M L)

theorem RealCode.volume (h : RangeOK L ε δ) (u : C.Reliable (meshN k L ε δ) ε δ p) :
    1 ≤ p + (3*ε)^r * (M * (3/δ)^k) := by
  refine C.countingBound (f:=C.label (bins 0 δ)) ?_ h.positive.le u
    (h.resolution k) (h.count k)
  exact fun _ _ z => h.coincident (C.bounded (sample_cube _)) (C.bounded (sample_cube _)) z

theorem RealCode.sensitivity (h : RangeOK L ε δ)
    (u : C.Reliable (meshN k L ε δ) ε δ p) :
    1 ≤ p + (3*ε)^r * (M * (3*L/δ)^r) := by
  have b := h.rescaled
  have t := b.count r
  rw [div_div_eq_mul_div] at t
  refine C.countingBound (f:=fun x => digitize (bins 0 (δ/L)) (sample_cube x))
    ?_ h.positive.le u (h.resolution k) t
  intro x y z
  have v := b.coincident (sample_cube x) (sample_cube y) z
  have l := C.lip (sample_cube _) (sample_cube _) b.positive.le v
  rwa [mul_div_cancel₀ _ (zero_lt_one.trans_le h.slope).ne'] at l

theorem RealCode.limits (h : RangeOK L ε δ) (b : p ≤ 1/2)
    (u : C.Reliable (meshN k L ε δ) ε δ p) :
    1 ≤ p + (3*ε)^r * (M * (3/δ)^k) ∧
    1 ≤ p + (3*ε)^r * (M * (3*L/δ)^r) ∧
    (k ≤ r → δ ≤ ε → Regimes (5*ε) (M * (5*ε)^(r-k)) p (quota r k)
      (extent k δ) (L * extent k δ) k) :=
  ⟨C.volume h u,C.sensitivity h u,fun t g => C.rates h b t g u⟩

end
end Presentation.Mesh
