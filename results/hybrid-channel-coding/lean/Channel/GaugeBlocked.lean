import Channel.GaugeOrders
import Channel.Blocked

/-! Exact digital minima when a common reading is unavoidable. -/
namespace Channel.Modulus.Gauge
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {a ε δ p : ℝ} {r M : ℕ}

theorem common (w : Gauge ω) (d : scale ω ≤ δ ∨ 1/2 ≤ δ) (C : Code r M ω) :
    ∃ z, ∀ x, Cube x → Within δ (C.analog x) z := by
  rcases d with d|d
  · let T (i : Fin 1) := (fun x => C.analog x i - δ) '' {x | Cube x}
    have b (i) : BddAbove (T i) := by
      refine ⟨1-δ,?_⟩
      rintro _ ⟨x,u,rfl⟩
      exact sub_le_sub (C.bounded u i).2 le_rfl
    refine ⟨fun i => sSup (T i),?_⟩
    intro x u i
    have m : C.analog x i - δ ∈ T i := ⟨x,u,rfl⟩
    refine ⟨sub_le_iff_le_add.mp (le_csSup (b i) m),csSup_le ⟨_,m⟩ ?_⟩
    rintro _ ⟨y,v,rfl⟩
    have h := (within_dist (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w.scale_nonneg)).mpr
      (w.span C v u) i
    linarith [h.1]
  exact ⟨_,fun x v => Digital.blocked (Or.inr d) (C.bounded v)⟩

lemma to_digital (w : Gauge ω) (d : scale ω ≤ δ ∨ 1/2 ≤ δ) (C : Code r M ω) :
    ∃ D : RealCode r 1 M 1, Legal D ∧
      ∀ x, Cube x → ∀ ε, C.Good ε δ x → D.Good ε 1 x := by
  obtain ⟨z,h⟩ := w.common d C
  let D : RealCode r 1 M 1 := {
    analog := fun _ => 0, digital := C.digital, decode := fun i _ => C.decode i z,
    bounded := fun _ => zero_mem _, lip := fun _ _ v _ => Within.self _ (mul_nonneg zero_le_one v) }
  exact ⟨D,⟨C.tag,C.table.comp (measurable_fst.prodMk measurable_const)⟩,
    fun x u _ g _ _ => g _ (h x u)⟩

theorem all_iff (w : Gauge ω) (d : scale ω ≤ δ ∨ 1/2 ≤ δ) :
    All r ω ε δ M ↔ AllPoints r 1 1 ε 1 M := by
  constructor
  · rintro ⟨C,g⟩
    obtain ⟨D,l,h⟩ := w.to_digital d C
    exact ⟨D,l,fun x u => h _ u _ (g _ u)⟩
  exact fun g => (w.from_one (normalized ω) δ).all (standard_all w.shape g)

theorem worst_iff (w : Gauge ω) (d : scale ω ≤ δ ∨ 1/2 ≤ δ) :
    Worst r ω ε δ p M ↔ Channel.Worst r 1 1 ε 1 p M := by
  constructor
  · intro g μ v
    obtain ⟨C,E,e,t,f⟩ := g μ v
    obtain ⟨D,l,h⟩ := w.to_digital d C
    exact ⟨D,l,E,e,t,fun x u a => h _ u _ (f _ u a)⟩
  exact fun g => (w.from_one (normalized ω) δ).worst (flat w.shape g)

theorem blocked (w : Gauge ω) (d : scale ω ≤ δ ∨ 1/2 ≤ δ)
    (r : ℕ) (u : 0 < ε) (b : 0 ≤ p) (e : p < 1) :
    minimum (All r ω ε δ) = ⌈1/(2*ε)⌉₊ ^ r ∧
    size r ω ε δ p = ⌈(1-p)*(⌈1/(2*ε)⌉₊:ℝ)^r⌉₊ := by
  have x := exact_digital r 1 zero_le_one u zero_le_one b e (Or.inr (by norm_num))
  rw [size,show All r ω ε δ = AllPoints r 1 1 ε 1 from funext (fun _ => propext (w.all_iff d)),
    show Worst r ω ε δ p = Channel.Worst r 1 1 ε 1 p from funext (fun _ => propext (w.worst_iff d))]
  exact ⟨x.1,x.2.1⟩

end
end Channel.Modulus.Gauge
