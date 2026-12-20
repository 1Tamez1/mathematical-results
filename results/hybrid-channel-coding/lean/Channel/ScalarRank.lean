import Channel.ScalarQuery
import Channel.TheoremEight

/-! Composition of the scalar dichotomy with the side-information
result. The hard source and the constant are fixed before the modulus,
accuracy, failure probability and channel noise are chosen. -/
namespace Channel.ScalarQuery
open MeasureTheory Presentation.Mesh Query
open scoped Classical
noncomputable section

variable {d s m r M B : ℕ} {P : Problem d s m} {ω : ℝ → ℝ} {μ : Measure (Vec d)}
  {ε δ p C J : ℝ}

def Comparable (P : Problem d s m) (r : ℕ) (μ : Measure (Vec d)) (K : ℝ) :=
  1 ≤ K ∧ Query.Prior P μ ∧ ∀ ω, Modulus.Shape ω → ∀ ε δ p, Admissible 1 ε δ p →
    Order (All P ω ε δ) (Modulus.full r ε δ) K ∧
    Order (Worst P ω ε δ p) (Modulus.total r ω ε δ p) K ∧
    Order (Fixed P μ ω ε δ p) (Modulus.total r ω ε δ p) K

theorem chart_slice (A : Chart P (1+r) B C) (V : Slice P (1+r) J) (c : 1 ≤ C) (j : 1 ≤ J) :
    ∃ K : ℝ, Comparable P r (V.law (uniform (1+r))) K := by
  obtain ⟨D,a,h⟩ := Modulus.total_orders r
  have hard := V.prior (uniform_prior _)
  refine ⟨Query.cost (1+r) B D C J,Query.cost_one _ _ _ _ _,hard,?_⟩
  intro ω s ε δ p ok
  have u := ok.acc
  have v := ok.coarse
  have e := zero_lt_one.trans_le c
  have f := zero_le_one.trans j
  have sc := Modulus.total_stable r s ok.noise ok.risk (ok.half.trans (by norm_num))
  have pos := zero_le_one.trans (Modulus.total_one r ω u v δ p)
  have base := fun (t : ℝ) (g : 0 < t) (b : t ≤ 1) => h ω s t δ p (Query.shifted ok g b)
  refine ⟨?_,?_,?_⟩
  · have one : 0 ≤ Modulus.full r ε δ := (by positivity : 0 ≤ (1/ε)^r).trans
      (le_max_left _ _)
    exact Modulus.transport (ε:=ε) (T:=fun t => Modulus.full r t δ) (F:=fun t => Modulus.All (1+r) ω t δ)
      (F':=fun t => Modulus.All (1+r) ω t δ) (Modulus.full_stable r ok.noise)
      one u v a c j (fun t g b => (base t g b).1) (fun t g b => (base t g b).1)
      (fun _ z => all_down V s f u.le z) (fun _ z => all_up A s e u.le z)
  · exact Modulus.transport (ε:=ε) (T:=fun t => Modulus.total r ω t δ p)
      (F:=fun t => Modulus.Uniform (1+r) ω t δ p)
      (F':=fun t => Modulus.Worst (1+r) ω t δ p) sc pos u v a c j
      (fun t g b => (base t g b).2.2) (fun t g b => (base t g b).2.1)
      (fun _ z => fixed_down V s f u.le (z _ hard)) (fun _ z => worst_up A s e u.le z)
  exact Modulus.transport (ε:=ε) (T:=fun t => Modulus.total r ω t δ p)
      (F:=fun t => Modulus.Uniform (1+r) ω t δ p)
    (F':=fun t => Modulus.Worst (1+r) ω t δ p) sc pos u v a c j
    (fun t g b => (base t g b).2.2) (fun t g b => (base t g b).2.1)
    (fun _ z => fixed_down V s f u.le z) (fun _ z => worst_up A s e u.le z _ hard)

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem rank_orders (D : Pieces P ι) (q : 0 < D.rank) :
    ∃ μ K, Comparable P (D.rank-1) μ K := by
  obtain ⟨C,c,⟨A⟩⟩ := D.chart
  obtain ⟨J,j,⟨V⟩⟩ := D.slice
  have v : D.rank = 1+(D.rank-1) := by omega
  rw [v] at A V
  exact ⟨_,chart_slice A V c j⟩

lemma one (a : Query.Prior P μ) (b : Worst P ω ε δ p M) : (1:ℝ) ≤ M := by
  obtain ⟨F,_⟩ := b _ a
  exact_mod_cast (show 1 ≤ M from Nat.zero_lt_of_lt (F.digital 0).isLt)

theorem noiseless_one (D : Pieces P ι) (h : Modulus.Shape ω)
    (u : 0 < ε) (v : ε ≤ 1) (a : 0 ≤ p) (q : 0 < p ∨ Modulus.Steep ω) :
    Worst P ω ε 0 p 1 ∧ minimum (Worst P ω ε 0 p) = 1 := by
  obtain ⟨J,c,⟨A⟩⟩ := D.ambient
  have j := zero_lt_one.trans_le c
  have w : Modulus.Worst d ω (ε/J) 0 p 1 := by
    rcases q with b|b
    · exact (Modulus.positive_exception h d (div_pos u j) ((div_le_one j).mpr (v.trans c)) b).1
    exact (Modulus.infinite_zero h b d (div_pos u j) ((div_le_one j).mpr (v.trans c)) a).1
  have z : Worst P ω ε 0 p 1 := worst_up A h j u.le w
  obtain ⟨_,_,⟨S⟩⟩ := D.slice
  exact ⟨z,single_message z (fun _ b => one (S.prior (uniform_prior _)) b)⟩

omit [Nonempty ι] in
theorem rank_zero (D : Pieces P ι) (h : Modulus.Shape ω) (z : D.rank = 0)
    (δ : ℝ) : All P ω 0 δ 1 := by
  obtain ⟨G,b,_,g⟩ := D.side_only z
  let A : Code P 1 ω := {
    analog := fun _ => 0, digital := fun _ => 0, decode := fun _ y _ => G y
    bounded := fun _ _ _ => ⟨le_rfl,zero_le_one⟩
    control := fun _ _ _ _ => Within.self _ ((le_min zero_le_one dist_nonneg).trans
      (h.lower _ ⟨le_min zero_le_one dist_nonneg,min_le_left _ _⟩))
    tag := measurable_const, table := b.comp (measurable_fst.comp measurable_snd) }
  refine ⟨A,fun x hx z _ => ?_⟩
  change dist (P.value x) (G (P.side x)) ≤ 0
  rw [g _ hx,dist_self]

end
end Channel.ScalarQuery
