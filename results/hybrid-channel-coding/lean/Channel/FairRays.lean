import Channel.FairRecode
import Channel.Diagonal

/-! A hidden, prescribed seed for two noiseless outputs. Each input
misses at most r individual seeds, even for an uncountable seed space. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Ray
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {r k n : ℕ} {L ε p : ℝ}

lemma phases (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ a : Y → ℝ, Measurable a ∧ Function.Injective a ∧ ∀ y, a y ∈ Set.Icc (0:ℝ) (1/2) := by
  obtain ⟨f,m,w⟩ := Failure.embed_small (by norm_num : (0:ℝ) < 1/2)
  by_cases q : Countable Y
  · haveI := q
    obtain ⟨g,i⟩ := Countable.exists_injective_nat Y
    let j (y : Y) (_ : ℕ) := g y
    have d : Function.Injective j := fun _ _ e => i (congrFun e 0)
    exact ⟨f ∘ j,measurable_of_countable _,m.injective.comp d,fun _ => w _⟩
  let e := PolishSpace.measurableEquivOfNotCountable q Failure.uncountable_seq
  exact ⟨f ∘ e,m.measurable.comp e.measurable,m.injective.comp e.injective,fun _ => w _⟩

omit [MeasurableSpace Y] in
lemma walls [Nonempty (Fin r)] (v : 0 < n) (x : Vec r) {a : Y → ℝ}
    (i : Function.Injective a) (w : ∀ y, a y ∈ Set.Icc (0:ℝ) (1/2)) :
    ∃ T : Finset Y, T.card ≤ r ∧ ∀ y, height n (a y) x ≤ 0 → y ∈ T := by
  let S := {y | height n (a y) x ≤ 0}
  let f y := nearest n (a y) x
  have t (y) (u : y ∈ S) : ∃ z : ℤ, n*x (f y) + a y = z := by
    change Fold.wave (n*x (f y)+a y) / (n:ℝ) ≤ 0 at u
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),zero_mul] at u
    obtain ⟨z,g⟩ := wave_close u
    exact ⟨z,sub_eq_zero.mp (abs_nonpos_iff.mp g)⟩
  have j : Set.InjOn f S := by
    intro y h z g b
    obtain ⟨d,q⟩ := t y h
    obtain ⟨e,u⟩ := t z g
    rw [b] at q
    obtain ⟨hy,hz⟩ := w y
    obtain ⟨gy,gz⟩ := w z
    have l : d < e+1 := by exact_mod_cast (show (d:ℝ) < e+1 by linarith)
    have m : e < d+1 := by exact_mod_cast (show (e:ℝ) < d+1 by linarith)
    have h : d = e := by omega
    subst d
    exact i (by linarith)
  have e := Set.Finite.of_injOn (fun y _ => Set.mem_univ (f y)) j Set.finite_univ
  refine ⟨e.toFinset,?_,fun _ h => e.mem_toFinset.mpr h⟩
  refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_).trans_eq
    (Finset.card_univ.trans (Fintype.card_fin r))
  rwa [e.coe_toFinset]

lemma blind_pair_joint [Nonempty (Fin r)] (v : 0 < n) (l : 1 ≤ L) :
    Joint (fun a : ℝ => blindPair r a v l) := by
  have z := pair_joint (r:=r) v l
  have f : Measurable (fun a : ℝ × Fin 1 × Vec 2 => ((0:ℝ),a.2)) :=
    measurable_const.prodMk measurable_snd
  exact ⟨z.analog,z.tag,z.decode.comp f⟩

lemma ray_recode {M : ℕ} {G : ℝ → RealCode r k M L} (c : Joint G)
    {a : Y → ℝ} (m : Measurable a) : Joint (fun y => G (a y)) :=
  ⟨c.analog.comp ((m.comp measurable_fst).prodMk measurable_snd),
    c.tag.comp ((m.comp measurable_fst).prodMk measurable_snd),
    c.decode.comp ((m.comp measurable_fst).prodMk measurable_snd)⟩

theorem rays_law [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (o : 2 ≤ k) (s : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (q : 0 ≤ p)
    (e : ∀ T : Finset Y, T.card ≤ r → ρ.real T ≤ p) :
    PrivateWith ρ r k L ε 0 p 1 := by
  have l := zero_le_one.trans s
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    have g := (everywhere_iff l u.le (le_refl (0:ℝ))).mpr (no_input k ε 0 s)
    exact g.privateWith l q _
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  obtain ⟨n,y,_⟩ := levels_bounds u v
  obtain ⟨a,m,i,w⟩ := phases Y
  let G (t : Y) := blindPair r (a t) n s
  have c : Joint G := ray_recode (blind_pair_joint (r:=r) n s) m
  have t : Actual G ρ ε 0 p := by
    intro x _
    obtain ⟨T,wt,g⟩ := walls n x i w
    refine (measureReal_mono ?_).trans (e T wt)
    intro j q
    obtain ⟨b,d⟩ := w j
    exact g _ (le_of_not_gt (fun z => q (blind_pair n s y ⟨b,by linarith⟩ z)))
  simpa only [Nat.add_sub_of_le o] using
    (private_inside c (fun _ _ => rfl) t l u.le (le_refl (0:ℝ))).pad (k-2) l u.le (le_refl (0:ℝ))

theorem rays_atomless [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (r : ℕ) (o : 2 ≤ k) (h : Admissible L ε 0 0) (e : ∀ y, ρ.real {y} ≤ 0) :
    PrivateWith ρ r k L ε 0 0 1 := by
  apply rays_law ρ o h.slope h.acc h.coarse h.risk
  intro T _
  have j : (T : Set Y) = ⋃ i ∈ T, ({i} : Set Y) := by ext; simp
  rw [j]
  exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_nonpos (fun i _ => e i))

end
end Channel.Domain
