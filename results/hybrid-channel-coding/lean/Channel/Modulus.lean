import Channel.ScalarZero

/-! Scalar codes subject to a concave modulus on the unit interval. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory Filter Set
open scoped Classical Topology
noncomputable section

variable {r M m : ℕ} {ω : ℝ → ℝ} {a b L ε δ p : ℝ} {x y : Vec r} {μ : Measure (Vec r)}

structure Shape (ω : ℝ → ℝ) : Prop where
  zero : ω 0 = 0
  mono : MonotoneOn ω (Icc 0 1)
  cont : ContinuousOn ω (Icc 0 1)
  concave : ConcaveOn ℝ (Icc 0 1) ω
  lower : ∀ t ∈ Icc (0:ℝ) 1, t ≤ ω t

lemma Shape.pos (s : Shape ω) (u : 0 < a) (v : a ≤ 1) : 0 < ω a :=
  u.trans_le (s.lower a ⟨u.le,v⟩)

lemma Shape.chord (s : Shape ω) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1) :
    ω b * a ≤ ω a * b := by
  rcases (ha.trans ab).eq_or_lt with z|z
  · have e := le_antisymm (ab.trans z.ge) ha
    rw [e,← z,s.zero,mul_zero]
  have v := s.concave.2 (show b ∈ Icc (0:ℝ) 1 from ⟨z.le,hb⟩)
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) (div_nonneg ha z.le)
    (sub_nonneg.mpr ((div_le_one z).mpr ab)) (add_sub_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    div_mul_cancel₀ _ z.ne',s.zero,mul_zero,add_zero,div_mul_eq_mul_div] at v
  rw [mul_comm]
  exact (div_le_iff₀ z).mp v

lemma Shape.early (s : Shape ω) (ha : 0 ≤ a) (ab : a ≤ b) (pb : 0 < b) (hb : b ≤ 1) :
    ω b / b * a ≤ ω a := by
  rw [div_mul_eq_mul_div,div_le_iff₀ pb]
  exact s.chord ha ab hb

lemma Shape.late (s : Shape ω) (ha : 0 < a) (ab : a ≤ b) (hb : b ≤ 1) :
    ω b ≤ ω a / a * b := by
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  exact s.chord ha.le ab hb

lemma Shape.small (s : Shape ω) (d : 0 < δ) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ ω t ≤ δ := by
  obtain ⟨v,pv,g⟩ := Metric.continuousOn_iff.mp s.cont 0 ⟨le_rfl,zero_le_one⟩ _ d
  let t := min 1 (v/2)
  have f : 0 < t := by unfold t; positivity
  have b : t ≤ 1 := min_le_left _ _
  have u := g t ⟨f.le,b⟩ (by rw [Real.dist_eq,sub_zero,abs_of_pos f]
                             exact (min_le_right _ _).trans_lt (by linarith))
  rw [s.zero,Real.dist_eq,sub_zero] at u
  exact ⟨t,f,b,(le_abs_self _).trans u.le⟩

lemma cube_dist (u : Cube x) (v : Cube y) : dist x y ≤ 1 := by
  refine (within_dist zero_le_one).mp fun i => ?_
  constructor <;> linarith [(u i).1,(u i).2,(v i).1,(v i).2]

def Controlled (ω : ℝ → ℝ) (f : Vec r → Vec 1) :=
  ∀ ⦃x y⦄, Cube x → Cube y → Within (ω (dist x y)) (f x) (f y)

lemma Controlled.continuous {f : Vec r → Vec 1} (c : Controlled ω f) (s : Shape ω) :
    ContinuousOn f (unitBox r) := by
  rw [Metric.continuousOn_iff]
  intro y v d pd
  obtain ⟨t,pt,h⟩ := Metric.continuousOn_iff.mp s.cont 0 ⟨le_rfl,zero_le_one⟩ _ pd
  refine ⟨t,pt,?_⟩
  intro x u w
  have e : dist x y ∈ Icc (0:ℝ) 1 := ⟨dist_nonneg,cube_dist u v⟩
  have q := h _ e (by simpa using w)
  rw [s.zero,Real.dist_eq,sub_zero] at q
  exact ((within_dist (dist_nonneg.trans (s.lower _ e))).mp (c u v)).trans_lt
    ((le_abs_self _).trans_lt q)

structure Code (r M : ℕ) (ω : ℝ → ℝ) where
  analog : Vec r → Vec 1
  digital : Vec r → Fin M
  decode : Fin M → Vec 1 → Vec r
  bounded : ∀ ⦃x⦄, Cube x → Cube (analog x)
  control : Controlled ω analog
  tag : Measurable digital
  table : Measurable (Function.uncurry decode)

def Code.Good (C : Code r M ω) (ε δ : ℝ) (x : Vec r) :=
  ∀ z, Within δ (C.analog x) z → Within ε x (C.decode (C.digital x) z)

def Pass (C : Code r M ω) (μ : Measure (Vec r)) (ε δ p : ℝ) :=
  ∃ E : Set (Vec r), MeasurableSet E ∧ μ.real E ≤ p ∧
    ∀ x, Cube x → x ∉ E → C.Good ε δ x

def Worst (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∀ μ : Measure (Vec r), Prior μ → ∃ C : Code r M ω, Pass C μ ε δ p

def Uniform (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∃ C : Code r M ω, Pass C (uniform r) ε δ p

def size (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) := minimum (Worst r ω ε δ p)

lemma Code.one (C : Code r M ω) : (1:ℝ) ≤ M :=
  by exact_mod_cast (show 1 ≤ M from Nat.zero_lt_of_lt (C.digital 0).isLt)

lemma Worst.one (w : Worst r ω ε δ p M) : (1:ℝ) ≤ M := by
  obtain ⟨C,_⟩ := w _ (uniform_prior r)
  exact C.one

def convert (C : RealCode r 1 M L) (c : Legal C) (h : Controlled ω C.analog) : Code r M ω :=
  ⟨C.analog,C.digital,C.decode,fun _ u => C.bounded u,h,c.digital,c.decode⟩

lemma flat_control (s : Shape ω) (C : RealCode r 1 M 1) : Controlled ω C.analog := by
  intro x y u v i
  have w := C.lip u v dist_nonneg ((within_dist dist_nonneg).mpr (le_refl (dist x y))) i
  have q := s.lower _ ⟨dist_nonneg,cube_dist u v⟩
  constructor <;> linarith [w.1,w.2]

lemma flat (s : Shape ω) (w : Channel.Worst r 1 1 ε δ p M) : Worst r ω ε δ p M := by
  intro μ u
  obtain ⟨C,c,h⟩ := w μ u
  exact ⟨convert C c (flat_control s C),h⟩

end
end Channel.Modulus

