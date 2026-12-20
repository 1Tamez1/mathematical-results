import Channel.Spanning
import Channel.Blocked
import Channel.Dense

/-! Exact rounding on deleting one axis. A single spanning fiber forces
the full interval covering number. The same integer is attained by
projection as long as the disturbance fits within the accuracy. -/
namespace Channel.Crossing
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k m M : ℕ} {f : Vec r → Vec k} {ε L δ : ℝ} {C : RealCode r k M L}

lemma interval (t : 0 < ε) (g : Fin M → ℝ)
    (a : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ i, s ≤ g i + ε ∧ g i ≤ s + ε) :
    ⌈1/(2*ε)⌉₊ ≤ M := by
  obtain ⟨n,e,w,_⟩ := Digital.tune t
  let v (i : Fin (n+1)) : Digital.Digits n 1 := fun _ => i
  choose h l u using fun i => a _ (Digital.vertex_cube (v i) 0)
  have f : Function.Injective h := by
    intro i j p
    have d := l i
    have b := u i
    rw [p] at d b
    have z : v i = v j := Digital.packed w (by
      intro q
      change Digital.vertex (v i) 0 ≤ Digital.vertex (v j) 0 + (ε+ε) ∧
        Digital.vertex (v j) 0 ≤ Digital.vertex (v i) 0 + (ε+ε)
      constructor <;> linarith [u j,l j])
    exact congrFun z 0
  simpa only [Fintype.card_fin,e] using Fintype.card_le_of_injective h f

theorem continuous_code (d : k < r) (e : ContinuousOn f (unitBox r)) (t : 0 < ε)
    (G : Fin M → Vec k → Vec r)
    (a : ∀ x, Cube x → ∃ i, Within ε x (G i (f x))) :
    ⌈1/(2*ε)⌉₊ ≤ M := by
  obtain ⟨p,i,S,_,_,b,v⟩ := spanning d e
  apply interval t (fun j => G j p i)
  intro z hz
  obtain ⟨x,hx,w⟩ := v z hz
  obtain ⟨j,g⟩ := a x (b x hx).1
  rw [(b x hx).2] at g
  exact ⟨j,w ▸ g i⟩

theorem entire_code (b : k < r) (a : Entire C ε δ) (l : 0 ≤ L)
    (t : 0 < ε) (d : 0 ≤ δ) : ⌈1/(2*ε)⌉₊ ≤ M :=
  continuous_code b (analog_lipschitz C l).continuousOn t C.decode fun x v =>
    ⟨C.digital x,a x v _ (Within.self _ d)⟩

theorem uniform_code (b : k < r) (a : Pass C (uniform r) ε δ 0)
    (l : 1 ≤ L) (t : 0 < ε) (d : 0 < δ) : ⌈1/(2*ε)⌉₊ ≤ M := by
  obtain ⟨A,_,_,_,q⟩ := a.extend_zero l t.le
  exact entire_code b (q 0 le_rfl d) (zero_le_one.trans l) t le_rfl

theorem projection (k m : ℕ) (l : 1 ≤ L) (t : 0 < ε) (d : δ ≤ ε) :
    AllPoints (k+m) k L ε δ (Digital.count m ε) := by
  obtain ⟨f,g,h,a⟩ := Digital.labels m t
  let tail (x : Vec (k+m)) : Vec m := fun i => x (Fin.natAdd k i)
  let A : RealCode (k+m) k (Digital.count m ε) L := {
    analog := project k m
    bounded := fun v i => v (i.castAdd m)
    lip := fun _ _ p q i =>
      ⟨(q _).1.trans (add_le_add le_rfl (le_mul_of_one_le_left p l)),
        (q _).2.trans (add_le_add le_rfl (le_mul_of_one_le_left p l))⟩
    digital := f ∘ tail
    decode := fun j y => Fin.addCases y (g j) }
  refine ⟨A,⟨h.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.natAdd k i)),?_⟩,
    ?_⟩
  · apply measurable_pi_lambda
    intro i
    cases i using Fin.addCases with
    | left i =>
      have u : Measurable (fun y : Vec k => y i) := measurable_pi_apply i
      simpa [A,Function.uncurry,Function.comp_def] using u.comp (measurable_snd (α:=Fin (Digital.count m ε)))
    | right i =>
      have u : Measurable (fun j => g j i) := Measurable.of_discrete
      simpa [A,Function.uncurry,Function.comp_def] using u.comp (measurable_fst (β:=Vec k))
  intro x v y u i
  have z := a (tail x) (fun j => v (Fin.natAdd k j))
  cases i using Fin.addCases with
  | left i =>
    have w : Within δ (project k m x) y := u
    simpa [A,project] using And.intro ((w i).1.trans (add_le_add le_rfl d))
      ((w i).2.trans (add_le_add le_rfl d))
  | right i => simpa [A,tail] using z i

theorem codimension_one (k : ℕ) (l : 1 ≤ L) (t : 0 < ε) (d : 0 ≤ δ) (u : δ ≤ ε) :
    Mall (k+1) k L ε δ = ⌈1/(2*ε)⌉₊ ∧
    (0 < δ → Mp (k+1) k L ε δ 0 = ⌈1/(2*ε)⌉₊ ∧
      minimum (UniformBudget (k+1) k L ε δ 0) = ⌈1/(2*ε)⌉₊) := by
  have h : AllPoints (k+1) k L ε δ ⌈1/(2*ε)⌉₊ := by
    simpa [Digital.count] using projection k 1 l t u
  constructor
  · refine le_antisymm (min_le_code h) ?_
    obtain ⟨A,_,g⟩ := min_spec ⟨_,h⟩
    exact entire_code (Nat.lt_succ_self k) g (zero_le_one.trans l) t d
  intro z
  have c := h.worst (le_refl 0)
  have q : UniformBudget (k+1) k L ε δ 0 ⌈1/(2*ε)⌉₊ := c _ (uniform_prior _)
  have g : ⌈1/(2*ε)⌉₊ ≤ minimum (UniformBudget (k+1) k L ε δ 0) := by
    obtain ⟨A,a⟩ := min_spec ⟨_,q⟩
    exact uniform_code (Nat.lt_succ_self k) a l t z
  exact ⟨le_antisymm (min_le_code c)
    (g.trans (min_le_code (show UniformBudget (k+1) k L ε δ 0 _ from
      (min_spec ⟨_,c⟩) _ (uniform_prior _)))),le_antisymm (min_le_code q) g⟩

end
end Channel.Crossing
