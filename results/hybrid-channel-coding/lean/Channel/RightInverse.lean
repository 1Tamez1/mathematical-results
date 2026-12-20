import Channel.TwoSlope

/-! No label. The rightmost inverse of the lower edge of a noise
interval is monotone. Even when that edge is outside the range, its
zero default preserves the full closed accuracy guarantee. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

structure Wire (L a b : ℝ) where
  send : ℝ → ℝ
  zero : send 0 = 0
  one : send 1 = 1
  order : StrictMono send
  speed : ∀ x y, x ≤ y → send y - send x ≤ L * (y-x)
  step : ∀ x, 0 ≤ x → x+a ≤ 1 → send x + b ≤ send (x+a)

variable {a b L ε δ x y z : ℝ} (F : Wire L a b)

def leftSet (F : Wire L a b) (z : ℝ) :=
  insert 0 {t | t ∈ Set.Icc (0:ℝ) 1 ∧ F.send t ≤ z}

lemma leftSet_mem (z : ℝ) : 0 ∈ leftSet F z := Set.mem_insert _ _

lemma leftSet_bounded (z : ℝ) : BddAbove (leftSet F z) := by
  refine ⟨1,?_⟩
  rintro t (rfl|v)
  · exact zero_le_one
  exact v.1.2

def inverse (F : Wire L a b) (z : ℝ) := sSup (leftSet F z)

lemma inverse_mono : Monotone (inverse F) := by
  intro u v w
  refine csSup_le_csSup (leftSet_bounded F v) ⟨0,leftSet_mem F u⟩ ?_
  rintro t (g|h)
  · exact Or.inl g
  exact Or.inr ⟨h.1,h.2.trans w⟩

lemma inverse_lo (ha : 0 ≤ a) (hx : x ∈ Set.Icc (0:ℝ) 1) (g : F.send x ≤ z+b) :
    x-a ≤ inverse F z := by
  by_cases t : x ≤ a
  · exact (sub_nonpos.mpr t).trans (le_csSup (leftSet_bounded F z) (leftSet_mem F z))
  have p := sub_nonneg.mpr (lt_of_not_ge t).le
  have v := F.step (x-a) p (by rw [sub_add_cancel]; exact hx.2)
  rw [sub_add_cancel] at v
  exact le_csSup (leftSet_bounded F z) (show x-a ∈ leftSet F z from Or.inr
    ⟨⟨p,by linarith [hx.2]⟩,by linarith⟩)

lemma inverse_hi (hx : x ∈ Set.Icc (0:ℝ) 1) (g : z ≤ F.send x) :
    inverse F z ≤ x := by
  refine csSup_le ⟨0,leftSet_mem F z⟩ ?_
  rintro t (rfl|h)
  · exact hx.1
  exact F.order.le_iff_le.mp (h.2.trans g)

lemma received (V : Wire L (2*ε) (2*δ)) (e : 0 ≤ ε)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (g : V.send x ≤ y+δ ∧ y ≤ V.send x+δ) :
    x ≤ inverse V (y-δ) + ε + ε ∧ inverse V (y-δ) + ε ≤ x+ε := by
  have a := inverse_lo V (by positivity) hx (show V.send x ≤ y-δ+2*δ by linarith)
  have b := inverse_hi V hx (show y-δ ≤ V.send x by linarith)
  constructor <;> linarith

lemma Wire.device (r : ℕ) (V : Wire L (2*ε) (2*δ)) (t : 0 ≤ ε) :
    AllPoints r r L ε δ 1 := by
  have p (x y u : ℝ) (z : 0 ≤ u) (h : x ≤ y+u) : V.send x ≤ V.send y + L*u := by
    have g := V.order.monotone h
    linarith [V.speed y (y+u) (by linarith)]
  let A : RealCode r r 1 L := {
    analog := fun x i => V.send (x i)
    digital := fun _ => 0
    decode := fun _ y i => inverse V (y i - δ) + ε
    bounded := fun v i =>
      ⟨V.zero.symm.le.trans (V.order.monotone (v i).1),
        (V.order.monotone (v i).2).trans V.one.le⟩
    lip := fun _ _ z h i => ⟨p _ _ _ z (h i).1,p _ _ _ z (h i).2⟩ }
  refine ⟨A,⟨measurable_const,?_⟩,fun x v y g i => received V t (v i) (g i)⟩
  apply measurable_pi_lambda
  intro i
  have m : Measurable (fun z : Fin 1 × Vec r => z.2 i) :=
    (show Measurable (fun y : Vec r => y i) from measurable_pi_apply i).comp measurable_snd
  exact ((inverse_mono V).measurable.comp (m.sub measurable_const)).add measurable_const

end
end Channel.Packing
