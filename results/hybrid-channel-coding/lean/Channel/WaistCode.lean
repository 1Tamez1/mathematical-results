import Channel.Content
import Channel.Dense

/-! A direct coding consequence of the continuous waist, independent
of both the change of mesh and the positive-noise coding theorem. -/
namespace Channel.Waist
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k M : ℕ} {f : Vec r → Vec k} {ε L δ : ℝ} {C : RealCode r k M L}

theorem continuous_code (e : ContinuousOn f (unitBox r)) (t : 0 < ε)
    (G : Fin M → Vec k → Vec r)
    (a : ∀ x, Cube x → ∃ i, dist x (G i (f x)) ≤ ε) :
    (1/ε)^(r-k) ≤ constant r k * M := by
  obtain ⟨y,_,d⟩ := waist e
  have b := d.closed t.le (fun i => G i y) (by intro x v q; rw [← q]; exact a x v)
  rw [div_pow,one_pow,div_le_iff₀ (pow_pos t _),mul_assoc]
  exact b

theorem entire_code (a : Entire C ε 0) (l : 0 ≤ L) (t : 0 < ε) :
    (1/ε)^(r-k) ≤ constant r k * M :=
  continuous_code (analog_lipschitz C l).continuousOn t C.decode fun x v =>
    ⟨C.digital x,(within_dist t.le).mp (a x v _ (Within.self _ le_rfl))⟩

theorem uniform_code (a : Pass C (uniform r) ε δ 0) (l : 1 ≤ L) (t : 0 < ε) (d : 0 < δ) :
    (1/ε)^(r-k) ≤ constant r k * M := by
  obtain ⟨A,_,_,_,q⟩ := a.extend_zero l t.le
  exact entire_code (q 0 le_rfl d) (zero_le_one.trans l) t

end
end Channel.Waist

