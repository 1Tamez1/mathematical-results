import Presentation.BoxPeel

/-! Uniform overlap on a target of bounded dimension and incidence.
There is no sparseness or support monotonicity assumption on cochains. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

variable [Fintype X] [Nonempty X]

theorem Sends.point (p : Sends S F) (z : Below S F 0) (w : Limited S F a) :
    1 ≤ a := by
  by_contra! h
  let x := Classical.arbitrary X
  have q : ∑ y ∈ S.base, F y [x] = 0 := by
    refine sum_eq_zero fun y u => ?_
    have e := S.bottom u
    obtain ⟨g,f,b⟩ := cofilling 0 (F y) (z.closed p.law y (Nat.zero_le _))
    have c := w y
    rw [e] at c
    have d := b.trans_lt (c.trans_lt h)
    rw [mass] at d
    have g0 : g [] = 0 := by split at d <;> first | assumption | linarith
    simp [← f,cob,g0]
  exact one_ne_zero ((p.total x).symm.trans q)

theorem Sends.lower (p : Sends S F) (z : Below S F k) (w : Limited S F a)
    (q : Degree S d) (ha : 0 ≤ a) : 1 ≤ (d+1 : ℝ)^k * a := by
  induction k generalizing F a with
  | zero => simpa using p.point z w
  | succ k ih =>
    obtain ⟨H,r,v,s⟩ := p.peel z w q ha
    rw [pow_succ,mul_assoc]
    exact ih r v s (by positivity)

theorem Sends.overlap [Fintype Y] (p : Sends S F) (z : Below S F k) (q : Degree S d) :
    ∃ y, 1 ≤ (d+1 : ℝ)^k * mass (S.dim y+1) (F y) := by
  have tb : S.base.Nonempty := by
    by_contra e
    have h := p.total (Classical.arbitrary X)
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at h
    exact zero_ne_one h
  obtain ⟨y,_,b⟩ := univ.exists_max_image (fun y => mass (S.dim y+1) (F y))
    (tb.mono (subset_univ _))
  exact ⟨y,p.lower z (fun i => b i (mem_univ i)) q (mass_nonneg _ _)⟩

end
end Presentation.Mesh
