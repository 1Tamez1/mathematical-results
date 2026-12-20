import Channel.FullLimit

/-! Pair a zero-tag wire on the first k axes with all the midpoint
tags on the remaining axes. Joint Borel legality is preserved. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

lemma tail (m : ℕ) (u : 0 < ε) (a : AllPoints k k L ε δ 1) :
    AllPoints (k+m) k L ε δ (Digital.count m ε) := by
  obtain ⟨B,h,w⟩ := a
  obtain ⟨f,g,b,z⟩ := Digital.labels m u
  let X (x : Vec (k+m)) : Vec k := fun i => x (i.castAdd m)
  let Y (x : Vec (k+m)) : Vec m := fun i => x (Fin.natAdd k i)
  have c {x : Vec (k+m)} (v : Cube x) : Cube (X x) := fun i => v (i.castAdd m)
  let A : RealCode (k+m) k (Digital.count m ε) L := {
    analog := B.analog ∘ X
    bounded := fun v => B.bounded (c v)
    lip := fun a b e r => B.lip (c a) (c b) e (fun i => r (i.castAdd m))
    digital := f ∘ Y
    decode := fun j y => Fin.addCases (B.decode 0 y) (g j) }
  refine ⟨A,⟨b.comp (measurable_pi_lambda Y fun i => measurable_pi_apply (Fin.natAdd k i)),?_⟩,
    fun x v y q i => ?_⟩
  · have s : Measurable (fun y : Vec k => B.decode 0 y) :=
      h.decode.comp (measurable_const.prodMk measurable_id)
    apply measurable_pi_lambda
    intro i
    cases i using Fin.addCases with
    | left i =>
      have t : Measurable (fun z : Fin (Digital.count m ε) × Vec k => B.decode 0 z.2 i) :=
        ((measurable_pi_apply i).comp s).comp measurable_snd
      simpa [A,Function.uncurry,Function.comp_def] using t
    | right i =>
      have t : Measurable (fun j => g j i) := Measurable.of_discrete
      simpa [A,Function.uncurry,Function.comp_def] using t.comp (measurable_fst (β:=Vec k))
  cases i using Fin.addCases with
  | left i =>
    have t := w _ (c v) y q i
    rw [Subsingleton.elim (B.digital (X x)) (0:Fin 1)] at t
    simpa [A,X] using t
  | right i =>
    have t := z (Y x) (fun j => v (Fin.natAdd k j)) i
    simpa [A,Y] using t

theorem upper (j : k ≤ r) (l : 1 ≤ L) (t : 0 < ε) (v : ε ≤ 1) (g : Allows L ε δ) :
    AllPoints r k L ε δ (perAxis ε ^ (r-k)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le j
  rw [Nat.add_sub_cancel_left]
  exact tail m t (no_tag k l t v g)

end
end Channel.Saturation
