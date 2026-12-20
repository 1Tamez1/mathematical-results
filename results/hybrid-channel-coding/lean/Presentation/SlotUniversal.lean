import Presentation.SlotHigh

/-! A single, explicit finite test law is sufficient up to a fixed
alphabet factor, with no change to noise, tolerance, sensitivity, or
exception probability. The resulting scheme uses a short public seed. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

theorem RealCode.transfer (C : RealCode (k+m) k M L) (h : RangeOK L ε δ)
    (t : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1/2)
    (g : C.Reliable (meshN k L ε δ) ε δ p) :
    Transfer k m M L ε δ p (comparison k m) := by
  obtain ⟨z,y,q⟩ := levels_bounds h.tolerance t
  have b := fixed_comparison k m
  rcases le_total ε δ with d|d
  · exact b.high h t a e z y q d (C.volume h g)
  have f : 0 < M := Nat.zero_lt_of_lt (C.digital 0).isLt
  have v := C.witness h e d g
  exact b.low h a (by linarith) z y q d f
    (v.fund h.tolerance t q h.positive (zero_lt_one.trans_le h.slope))

theorem test_law (k m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {L ε δ p : ℝ} {M : ℕ}, RangeOK L ε δ →
      ε ≤ 1 → 0 ≤ p → p ≤ 1/2 →
      ∀ C : RealCode (k+m) k M L, C.Reliable (meshN k L ε δ) ε δ p →
      ∃ (M' P : ℕ) (F : Fin P → RealCode (k+m) k M' L),
        0 < P ∧ p*P ≤ D ∧ (M':ℝ) ≤ D*M ∧
        ∀ x, Cube x →
          ((univ.filter (fun i => ¬(F i).Good ε δ x)).card:ℝ) ≤ p*P :=
  ⟨comparison k m,(fixed_comparison k m).one,
    fun h t a e C g => C.transfer h t a e g⟩

theorem RealCode.transfer_distribution [Fintype X] (C : RealCode (k+m) k M L)
    (h : RangeOK L ε δ) (t : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1/2)
    (g : C.Reliable (meshN k L ε δ) ε δ p)
    (x : X → Vector (k+m)) (f : ∀ i, Cube (x i)) (μ : X → ℝ)
    (u : ∀ i, 0 ≤ μ i) (b : ∑ i, μ i = 1) :
    ∃ (N : ℕ) (A : RealCode (k+m) k N L),
      (N:ℝ) ≤ comparison k m * M ∧
      ∑ i ∈ univ.filter (fun i => ¬A.Good ε δ (x i)), μ i ≤ p := by
  obtain ⟨N,P,F,z,_,v,w⟩ := C.transfer h t a e g
  obtain ⟨i,q⟩ := w.select z x f μ u
  rw [b,mul_one] at q
  exact ⟨N,F i,v,q⟩

end
end Presentation.Mesh
