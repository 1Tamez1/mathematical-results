import Channel.ChartCode

/-! Converse on one fixed side fiber. Clipping the reconstructed cube
point permits a loss in accuracy capped at one, even at large tolerances. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {d s m r k M : ℕ} {L ε δ p C : ℝ} {ν : Measure (Vec r)}
  {P : Problem d s m}

def clip (x : Vec r) : Vec r := fun i => min 1 (max 0 (x i))

lemma clip_cube (x : Vec r) : Cube (clip x) := fun _ =>
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma clip_meas : Measurable (clip (r:=r)) :=
  (show Continuous (clip (r:=r)) by unfold clip; fun_prop).measurable

lemma clip_near {x : Vec r} (v : Cube x) (y : Vec r) :
    dist x (clip y) ≤ min 1 (dist x y) := by
  apply le_min
  · apply (within_dist zero_le_one).mp
    intro i
    have q := clip_cube y i
    constructor <;> linarith [(v i).1,(v i).2]
  apply (within_dist dist_nonneg).mp
  intro i
  have g := (within_dist dist_nonneg).mpr (le_refl (dist x y)) i
  have t := v i
  have z : 0 ≤ dist x y := dist_nonneg
  simp only [clip]
  constructor
  · rw [← min_add_add_right]
    apply le_min
    · linarith
    exact g.1.trans (add_le_add (le_max_right _ _) le_rfl)
  exact min_le_of_right_le (max_le (by linarith) g.2)

namespace Slice

variable (A : Slice P r C) (F : Code P k M L)

def law (ν : Measure (Vec r)) : Measure (Vec d) := ν.map A.point

lemma prior (p : Channel.Prior ν) : Prior P (A.law ν) := by
  refine ⟨prob_map p.1 A.point_meas,?_⟩
  rw [ae_iff]
  change ν.map A.point P.domainᶜ = 0
  rw [Measure.map_apply A.point_meas P.compact.isClosed.measurableSet.compl]
  exact ae_iff.mp (p.2.mono fun x hx => A.inside x hx)

def restrict (l : 0 ≤ L) : RealCode r k M L where
  analog x := F.analog (A.point x)
  bounded := fun v => F.bounded _ (A.inside _ v)
  lip := by
    intro x y t vx vy pt u
    apply (within_dist (mul_nonneg l pt)).mpr
    exact (F.speed _ (A.inside _ vx) _ (A.inside _ vy)).trans
      (mul_le_mul_of_nonneg_left ((A.nonexp x vx y vy).trans ((within_dist pt).mp u)) l)
  digital x := F.digital (A.point x)
  decode i z := clip (A.read (F.decode i A.fixed z))

lemma legal (l : 0 ≤ L) : Legal (A.restrict F l) := by
  refine ⟨F.tag.comp A.point_meas,?_⟩
  exact clip_meas.comp (A.read_meas.comp (F.table.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))

lemma good (l : 0 ≤ L) (c : 0 ≤ C) (u : 0 ≤ ε) {x : Vec r} (vx : Cube x)
    (w : F.Good ε δ (A.point x)) : (A.restrict F l).Good (min 1 (C*ε)) δ x := by
  intro z hz
  have g := w _ hz
  rw [A.constant _ vx] at g
  apply (within_dist (le_min zero_le_one (mul_nonneg c u))).mpr
  exact (clip_near vx _).trans (min_le_min le_rfl
    ((A.correct _ vx _).trans (mul_le_mul_of_nonneg_left g c)))

lemma passes (l : 0 ≤ L) (c : 0 ≤ C) (u : 0 ≤ ε)
    (w : Pass F (A.law ν) ε δ p) : Channel.Pass (A.restrict F l) ν (min 1 (C*ε)) δ p := by
  obtain ⟨E,z,h,g⟩ := w
  exact ⟨A.legal F l,A.point ⁻¹' E,A.point_meas z,(prob_event A.point_meas z).trans_le h,
    fun x v q => A.good F l c u v (g _ (A.inside x v) q)⟩

include A

theorem all (l : 0 ≤ L) (c : 0 ≤ C) (u : 0 ≤ ε)
    (w : AllPoints P k L ε δ M) : Channel.AllPoints r k L (min 1 (C*ε)) δ M := by
  obtain ⟨G,h⟩ := w
  exact ⟨A.restrict G l,A.legal G l,fun x v => A.good G l c u v (h _ (A.inside x v))⟩

theorem worst (l : 0 ≤ L) (c : 0 ≤ C) (u : 0 ≤ ε)
    (w : Worst P k L ε δ p M) : Channel.Worst r k L (min 1 (C*ε)) δ p M := by
  intro μ prior
  obtain ⟨G,g⟩ := w _ (A.prior prior)
  exact ⟨_,A.passes G l c u g⟩

end Slice
end
end Channel.Query

