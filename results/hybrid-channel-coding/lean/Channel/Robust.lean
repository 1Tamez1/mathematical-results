import Channel.Fibers

/-! Noiseless all-points criterion. Robustification is used only
against a converse allowing arbitrary (even nonmeasurable) labels. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k m M : ℕ} {L ε δ ρ p : ℝ}

lemma good_smaller {C : RealCode r k M L} {x : Vec r}
    (h : C.Good ε δ x) (t : ρ ≤ δ) : C.Good ε ρ x :=
  fun _ e => h _ fun i => ⟨(e i).1.trans (add_le_add le_rfl t),(e i).2.trans (add_le_add le_rfl t)⟩

lemma AllPoints.smaller (h : AllPoints r k L ε δ M) (t : ρ ≤ δ) :
    AllPoints r k L ε ρ M := by
  obtain ⟨C,c,g⟩ := h
  exact ⟨C,c,fun x v => good_smaller (g x v) t⟩

lemma Worst.smaller (h : Worst r k L ε δ p M) (t : ρ ≤ δ) :
    Worst r k L ε ρ p M := by
  intro μ u
  obtain ⟨C,c,E,b,f,g⟩ := h μ u
  exact ⟨C,c,E,b,f,fun x v a => good_smaller (g x v a) t⟩

theorem robustify (C : RealCode r k M L) (v : Entire C ε 0) (e : 0 < ε) (l : 1 ≤ L) :
    ∃ δ > 0, δ ≤ 1 ∧ δ ≤ 2*ε ∧ ∃ A : RealCode r k (M*3^k) L, Entire A (2*ε) δ := by
  obtain ⟨η,d,U,t⟩ := thick_fibers C v e (zero_le_one.trans l)
  let δ := min (η/2) (min 1 (2*ε))
  have a : 0 < δ := by unfold δ; positivity
  have b : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have f : δ ≤ 1 ∧ δ ≤ 2*ε := le_min_iff.mp (min_le_right _ _)
  let q (x) := reading δ (C.analog x)
  have ex (x : Vec r) : ∃ i, Cube x → Within (2*ε) x (U (node δ (q x)) i) := by
    by_cases h : Cube x
    · obtain ⟨c,g⟩ := node_spec a (C.bounded h)
      obtain ⟨i,s⟩ := t _ c x h (g.trans_lt b)
      exact ⟨i,fun _ => s⟩
    exact ⟨C.digital 0,fun z => (h z).elim⟩
  let B : (Fin M × (Fin k → Fin 3)) ≃ Fin (M*3^k) := Fintype.equivFinOfCardEq (by simp)
  let A : RealCode r k (M*3^k) L := {
    analog := C.analog
    bounded := C.bounded
    lip := C.lip
    digital := fun x => B (Classical.choose (ex x),shade (q x))
    decode := fun i z => U (node δ (restore (B.symm i).2 (reading δ z))) (B.symm i).1 }
  refine ⟨δ,a,f.1,f.2,A,fun x hx z hz => ?_⟩
  have n : nearby (q x) (reading δ z) := reading_near a hz
  simp only [A,Equiv.symm_apply_apply,restore_correct n]
  exact Classical.choose_spec (ex x) hx

def fiberLoss (k m : ℕ) := (3:ℝ)^k * 10^m / quota (k+m) k

theorem fiber_lower (C : RealCode (k+m) k M L) (v : Entire C ε 0) (e : 0 < ε)
    (l : 1 ≤ L) : (1/ε)^m ≤ fiberLoss k m * M := by
  obtain ⟨δ,a,b,d,A,h⟩ := robustify C v e l
  have w : A.Reliable (meshN k L (2*ε) δ) (2*ε) δ 0 :=
    ⟨∅,by simp [fraction],fun _ _ => h _ (sample_cube _)⟩
  have c := A.perfect ⟨l,by positivity,a,b⟩ (Nat.le_add_right k m) d w
  rw [add_tsub_cancel_left,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show 5*(2*ε) = 10*ε by ring,mul_pow] at c
  rw [fiberLoss,div_mul_eq_mul_div,le_div_iff₀ (quota_pos _ _),div_pow,one_pow,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

lemma zero_price (k m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) :
    allPrice (k+m) k (1/ε) L 0 = (1/ε)^m := by
  have a := (one_le_div u).mpr v
  rw [allPrice_reduced k m (by positivity) le_rfl zero_le_one l]
  apply max_eq_right
  rw [floorPrice,volume_factor]
  exact max_le (one_le_pow₀ a) (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (by simp)))

lemma noiseless_project (k m : ℕ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) :
    ∃ M, AllPoints (k+m) k L ε 0 M ∧ (M:ℝ) ≤ flatLoss k m * (1/ε)^m := by
  obtain ⟨n,t,_⟩ := levels_bounds u v
  refine ⟨_,(projected k m u t n l).smaller u.le,?_⟩
  have e := projection_high k m u v le_rfl
  rwa [volume_factor,one_div_mul_cancel u.ne',one_pow,mul_one] at e

theorem noiseless_all (k m : ℕ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) :
    Order (AllPoints (k+m) k L ε 0) (allPrice (k+m) k (1/ε) L 0)
      (max (fiberLoss k m) (flatLoss k m)) := by
  rw [zero_price k m u v l]
  obtain ⟨A,h,b⟩ := noiseless_project k m l u v
  refine ⟨?_,A,h,b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  rintro M ⟨C,_,g⟩
  exact (fiber_lower C g u l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end
end Channel
