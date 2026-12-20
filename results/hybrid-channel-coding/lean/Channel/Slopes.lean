import Channel.ModPositive

/-! The limiting slope dichotomy. A finite limit controls the entire
modulus by a line, so Proposition 6 applies with its unchanged constant. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory Filter Set
open scoped Classical Topology
noncomputable section

variable {m r M : ℕ} {ω : ℝ → ℝ} {a b L ε p : ℝ}

def slope (ω : ℝ → ℝ) (t : ℝ) := ω t / t
def FiniteSlope (ω : ℝ → ℝ) := ∃ L, Tendsto (slope ω) (𝓝[>] 0) (𝓝 L)
def Steep (ω : ℝ → ℝ) := Tendsto (slope ω) (𝓝[>] 0) atTop

lemma ratio_anti (s : Shape ω) : AntitoneOn (slope ω) (Ioc 0 1) := by
  intro x hx y hy w
  rw [slope,slope,div_le_div_iff₀ hy.1 hx.1]
  exact s.chord hx.1.le w hy.2

lemma ratio_near (s : Shape ω) (v : a ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), slope ω a ≤ slope ω t := by
  filter_upwards [Ioc_mem_nhdsGT v.1] with t ht
  exact ratio_anti s ⟨ht.1,ht.2.trans v.2⟩ v ht.2

theorem dichotomy (s : Shape ω) : FiniteSlope ω ∨ Steep ω := by
  let V := slope ω '' Ioc (0:ℝ) 1
  by_cases h : BddAbove V
  · left
    refine ⟨sSup V,tendsto_order.mpr ⟨?_,?_⟩⟩
    · intro a ha
      obtain ⟨y,⟨t,ht,rfl⟩,g⟩ := exists_lt_of_lt_csSup
        (show V.Nonempty from ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩) ha
      exact (ratio_near s ht).mono fun _ v => g.trans_le v
    intro b hb
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact (le_csSup h (show slope ω t ∈ V from ⟨t,ht,rfl⟩)).trans_lt hb
  right
  refine tendsto_atTop.mpr ?_
  intro a
  obtain ⟨y,⟨t,ht,rfl⟩,g⟩ := not_bddAbove_iff.mp h a
  exact (ratio_near s ht).mono fun _ v => g.le.trans v

lemma controlled_line (s : Shape ω) (g : Tendsto (slope ω) (𝓝[>] 0) (𝓝 L))
    (h : a ∈ Icc (0:ℝ) 1) : ω a ≤ L*a := by
  rcases h.1.eq_or_lt with e|e
  · rw [← e,s.zero,mul_zero]
  exact (div_le_iff₀ e).mp (ge_of_tendsto g (ratio_near s ⟨e,h.2⟩))

lemma finite_uniform (s : Shape ω) (g : FiniteSlope ω)
    (u : 0 < ε) (c : Uniform (1+m) ω ε 0 0 M) :
    (1/ε)^m ≤ scalarLoss m * M := by
  obtain ⟨C,E,hE,z,e⟩ := c
  obtain ⟨L,h⟩ := g
  have v := controlled_line s h (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have pl : 0 ≤ L := by linarith [s.lower 1 ⟨zero_le_one,le_rfl⟩]
  let A : RealCode (1+m) 1 M L := {
    analog := C.analog, digital := C.digital, decode := C.decode
    bounded := fun x => C.bounded x
    lip := by
      intro x y t vx vy pt w i
      have q := (controlled_line s h ⟨dist_nonneg,cube_dist vx vy⟩).trans
        (mul_le_mul_of_nonneg_left ((within_dist pt).mp w) pl)
      exact ⟨(C.control vx vy i).1.trans (add_le_add le_rfl q),
        (C.control vx vy i).2.trans (add_le_add le_rfl q)⟩ }
  exact proposition_six (C:=A) ⟨⟨C.tag,C.table⟩,E,hE,z,e⟩ u pl

theorem finite_zero (s : Shape ω) (g : FiniteSlope ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) :
    Order (Worst (1+m) ω ε 0 0) ((1/ε)^m) (scalarFactor m) ∧
    Order (Uniform (1+m) ω ε 0 0) ((1/ε)^m) (scalarFactor m) := by
  obtain ⟨M,c,w⟩ := (scalar_zero m u v le_rfl).1.2
  have low (i) (p : Uniform (1+m) ω ε 0 0 i) : (1/ε)^m ≤ scalarFactor m * i :=
    (finite_uniform s g u p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨⟨fun i a => low i (a _ (uniform_prior _)),M,flat s c,w⟩,
    low,M,flat s c _ (uniform_prior _),w⟩

theorem positive_exception (s : Shape ω) (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (q : 0 < p) :
    Worst r ω ε 0 p 1 ∧ size r ω ε 0 p = 1 := by
  have e := flat s (Ray.scalar_worst r u v le_rfl q)
  exact ⟨e,single_message e (fun _ c => c.one)⟩

end
end Channel.Modulus

