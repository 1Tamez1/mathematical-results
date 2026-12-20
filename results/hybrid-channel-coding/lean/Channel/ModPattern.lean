import Channel.ModCone
import Channel.GridOrder

/-! Exact finite conditions for a concave scalar signal. These take the
same form as the Lipschitz conditions, with the speed bound replaced by
the allowed modulus on input distances. -/
namespace Channel.Modulus.Mesh
open Presentation.Mesh MeasureTheory Finset Regular
open scoped Classical
noncomputable section

variable {n r M B D : ℕ} {a ε δ p : ℝ} {ω : ℝ → ℝ} {C : Code r M ω}

def Feasible (f : Point n r → Vec 1) (tag : Point n r → Fin M) (E : Finset (Point n r))
    (ω : ℝ → ℝ) (ε δ p : ℝ) :=
  fraction n r E.card ≤ p ∧ (∀ i, Cube (f i)) ∧
  (∀ i j, Within (ω (dist (sample i) (sample j))) (f i) (f j)) ∧
  ∀ i, i ∉ E → ∀ j, j ∉ E → tag i = tag j → Within (δ+δ) (f i) (f j) →
    Within (ε+ε) (sample i) (sample j)

lemma allow (w : Pass C (grid n r) ε δ p) :
    ∃ E : Finset (Point n r), fraction n r E.card ≤ p ∧
      ∀ i, i ∉ E → C.Good ε δ (sample i) := by
  obtain ⟨E,e,u,g⟩ := w
  rw [grid_rate _ e] at u
  exact ⟨_,u,fun i h => g _ (sample_cube i) fun b => h (mem_filter.mpr ⟨mem_univ _,b⟩)⟩

lemma realize {f : Point n r → Vec 1} {tag : Point n r → Fin M} {E : Finset (Point n r)}
    (s : Shape ω) (d : 0 ≤ δ) (w : Feasible f tag E ω ε δ p) :
    Grid r ω n ε δ p M := by
  obtain ⟨b,v,t,c⟩ := w
  obtain ⟨G,ran,ctrl,g⟩ := cone_extension s (fun i => sample_cube i) v t
  obtain ⟨D,m,h⟩ := finite_decoder d c
  let idx := Function.invFun (sample (n:=n) (r:=r))
  have inv : ∀ i, idx (sample i) = i := Function.leftInverse_invFun sample_inj
  obtain ⟨a,u,e⟩ := finite_tag _ (Set.finite_range (sample (n:=n) (r:=r))) (tag ∘ idx)
  let C : Code r M ω := ⟨G,a,D,fun _ x => ran _ x,ctrl,u,m⟩
  let U := (sample '' (E : Set (Point n r))) ∪ (points n r)ᶜ
  have B : MeasurableSet U := (E.finite_toSet.image sample).measurableSet.union
    (Set.finite_range _).measurableSet.compl
  have y : missed n U = E := by
    ext x
    simp [missed,U,member x,sample_inj.eq_iff]
  refine ⟨C,U,B,by rwa [grid_rate n B,y],?_⟩
  intro x hx z
  obtain ⟨i,rfl⟩ : x ∈ points n r := by_contra fun b => z (Or.inr b)
  intro w hw
  change Within δ (G (sample i)) w at hw
  rw [g] at hw
  change Within ε (sample i) (D (a (sample i)) w)
  rw [e _ (member i),Function.comp_apply,inv]
  exact h i (fun v => z (Or.inl ⟨i,v,rfl⟩)) w hw

theorem finite_iff (n r M : ℕ) (s : Shape ω) (d : 0 ≤ δ) (ε p : ℝ) :
    Grid r ω n ε δ p M ↔
      ∃ (f : Point n r → Vec 1) (tag : Point n r → Fin M) (E : Finset (Point n r)),
        Feasible f tag E ω ε δ p := by
  constructor
  · rintro ⟨A,t⟩
    obtain ⟨E,b,g⟩ := allow t
    refine ⟨A.analog ∘ sample,A.digital ∘ sample,E,b,
      fun i => A.bounded (sample_cube i),fun i j => A.control (sample_cube i) (sample_cube j),?_⟩
    intro i hi j hj eq q
    obtain ⟨z,u,v⟩ := Sample.common q
    have a := g i hi z u
    change A.digital (sample i) = A.digital (sample j) at eq
    rw [eq] at a
    exact a.triangle (g j hj z v)
  rintro ⟨_,_,_,w⟩
  exact realize s d w

end
end Channel.Modulus.Mesh
