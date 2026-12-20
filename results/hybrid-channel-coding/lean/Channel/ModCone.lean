import Channel.PairTest
import Channel.ModTest

/-! A cone extension for concave moduli. Concavity and monotonicity
also cover the case where a sum of distances exceeds the domain of ω.
Finite candidate patterns give Borel decoders at closed thresholds. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {r k M : ℕ} {a b c ε δ : ℝ} {ω : ℝ → ℝ}

lemma Shape.subadd (s : Shape ω) (u : a ∈ Set.Icc (0:ℝ) 1) (v : b ∈ Set.Icc (0:ℝ) 1)
    (w : c ∈ Set.Icc (0:ℝ) 1) (h : c ≤ a+b) :
    ω c ≤ ω a + ω b := by
  rcases le_or_gt c a with q|q
  · exact (s.mono w u q).trans (le_add_of_nonneg_right (v.1.trans (s.lower _ v)))
  rcases le_or_gt c b with t|t
  · exact (s.mono w v t).trans (le_add_of_nonneg_left (u.1.trans (s.lower _ u)))
  apply le_of_mul_le_mul_right _ (u.1.trans_lt q)
  have f := mul_le_mul_of_nonneg_left h (w.1.trans (s.lower _ w))
  linarith [s.chord u.1 q.le w.2,s.chord v.1 t.le w.2]

lemma Shape.triangle (s : Shape ω) {x y z : Vec r} (u : Cube x) (v : Cube y) (w : Cube z) :
    ω (dist x z) ≤ ω (dist x y) + ω (dist y z) :=
  s.subadd ⟨dist_nonneg,cube_dist u v⟩ ⟨dist_nonneg,cube_dist v w⟩
    ⟨dist_nonneg,cube_dist u w⟩ (dist_triangle _ _ _)

lemma Shape.nonneg (s : Shape ω) {x y : Vec r} (u : Cube x) (v : Cube y) :
    0 ≤ ω (dist x y) := dist_nonneg.trans (s.lower _ ⟨dist_nonneg,cube_dist u v⟩)

theorem cone_extension [Nonempty ι] (s : Shape ω) {x : ι → Vec r} {f : ι → Vec 1}
    (a : ∀ i, Cube (x i)) (b : ∀ i, Cube (f i))
    (w : ∀ i j, Within (ω (dist (x i) (x j))) (f i) (f j)) :
    ∃ G : Vec r → Vec 1, (∀ y, Cube y → Cube (G y)) ∧ Controlled ω G ∧
      ∀ i, G (x i) = f i := by
  let R (y : Vec r) (d : Fin 1) (i : ι) := f i d - ω (dist (x i) y)
  let G (y : Vec r) (d : Fin 1) := max 0 (univ.sup' univ_nonempty (R y d))
  have g (y d i) : R y d i ≤ G y d :=
    (le_sup' (R y d) (mem_univ i)).trans (le_max_right _ _)
  have bound (y d u) (z : 0 ≤ u) (h : ∀ i, R y d i ≤ u) : G y d ≤ u :=
    max_le z (sup'_le _ _ (fun i _ => h i))
  have diff (y z : Vec r) (hy : Cube y) (hz : Cube z) (d : Fin 1) :
      G y d ≤ G z d + ω (dist y z) := by
    refine bound _ _ _ (add_nonneg (le_max_left _ _) (s.nonneg hy hz)) ?_
    intro i
    have e := g z d i
    unfold R at e ⊢
    linarith [s.triangle (a i) hy hz]
  refine ⟨G,fun y hy d => ⟨le_max_left _ _,bound _ _ _ zero_le_one fun i => ?_⟩,
    fun y z hy hz d => ⟨diff _ _ hy hz _,by rw [dist_comm]; exact diff _ _ hz hy _⟩,?_⟩
  · exact (sub_le_self _ (s.nonneg (a i) hy)).trans (b i d).2
  intro i
  funext d
  refine le_antisymm (bound _ _ _ (b i d).1 (fun j => ?_)) ?_
  · unfold R
    linarith [(w j i d).1]
  simpa only [R,dist_self,s.zero,sub_zero] using g (x i) d i

theorem finite_decoder {x : ι → Vec r} {f : ι → Vec k} {tag : ι → Fin M} {E : Finset ι}
    (d : 0 ≤ δ)
    (c : ∀ i, i ∉ E → ∀ j, j ∉ E → tag i = tag j → Within (δ+δ) (f i) (f j) →
      Within (ε+ε) (x i) (x j)) :
    ∃ D : Fin M → Vec k → Vec r, Measurable (Function.uncurry D) ∧
      ∀ i, i ∉ E → ∀ z, Within δ (f i) z → Within ε (x i) (D (tag i) z) := by
  let pattern (z : Vec k) (i : ι) : Bool := if dist (f i) z ≤ δ then true else false
  let S (v : Fin M × (ι → Bool)) (i : ι) := i ∉ E ∧ tag i = v.1 ∧ v.2 i = true
  let pass (v : Fin M × (ι → Bool)) :=
    ∀ i, S v i → ∀ j, S v j → Within (ε+ε) (x i) (x j)
  let dec (v : Fin M × (ι → Bool)) :=
    if h : pass v then (Sample.common_center x (S v) h).choose else 0
  have b : Measurable pattern := by
    apply measurable_pi_lambda
    intro i
    exact measurable_const.ite
      (measurableSet_le (measurable_const.dist measurable_id) measurable_const) measurable_const
  have h (z : Vec k) (i : ι) : pattern z i = true ↔ Within δ (f i) z := by
    simp [pattern,within_dist d]
  refine ⟨fun j z => dec (j,pattern z),(show Measurable dec from Measurable.of_discrete).comp
    (measurable_fst.prodMk (b.comp measurable_snd)),?_⟩
  intro i hi z t
  have w : pass (tag i,pattern z) := fun j u l v =>
    c _ u.1 _ v.1 (u.2.1.trans v.2.1.symm) (((h z j).mp u.2.2).triangle ((h z l).mp v.2.2))
  change Within ε (x i) (dec (tag i, pattern z))
  simp only [dec,dif_pos w]
  exact (Sample.common_center x _ w).choose_spec i ⟨hi,rfl,(h z i).mpr t⟩

end
end Channel.Modulus
