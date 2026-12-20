import Channel.QueryFrame
import Channel.ScalarZero

/-! Null exceptional sets and positive noise. Changing the digital
rule alone achieves the all-points criterion for every strictly smaller
radius, simultaneously, with no alphabet or accuracy loss. -/
namespace Channel
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r k M : ℕ} {ε L δ ρ : ℝ} {S E : Set (Vec r)} {C : RealCode r k M L}

lemma uniform_dense (b : MeasurableSet E) (v : (uniform r).real E ≤ 0) :
    unitBox r ⊆ closure (unitBox r \ E) := by
  haveI := (uniform_prior r).1
  have n : uniform r E = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm v measureReal_nonneg)
  rw [uniform,Measure.restrict_apply b] at n
  let I : Set (Vec r) := Set.univ.pi (fun _ => Set.Ioo (0:ℝ) 1)
  have o : IsOpen I := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have d : unitBox r ⊆ closure I := by
    unfold I
    rw [closure_pi_set]
    intro x h
    exact Set.mem_pi.mpr fun i _ => by rw [closure_Ioo zero_ne_one]; exact h i
  intro x hx
  refine mem_closure_iff.mpr fun O a t => ?_
  have h := mem_closure_iff.mp (d hx) O a t
  have p := (a.inter o).measure_pos volume h
  by_contra f
  apply p.ne'
  refine measure_mono_null (s:=O ∩ I) ?_ n
  rintro y ⟨yu,yi⟩
  have j (i : Fin r) : 0 < y i ∧ y i < 1 := Set.mem_pi.mp yi i (Set.mem_univ _)
  have w : Cube y := fun i => ⟨(j i).1.le,(j i).2.le⟩
  exact ⟨by_contra fun e => f ⟨y,yu,w,e⟩,little_mem.mpr fun i =>
    ⟨(j i).1.le,by simpa using (j i).2⟩⟩

lemma closure_tag {i : Fin M} {x : Vec r} (l : 1 ≤ L) (u : 0 ≤ ε)
    (s : S ⊆ unitBox r) (g : ∀ a ∈ S, C.Good ε δ a) (v : Cube x)
    (e : x ∈ closure {y | y ∈ S ∧ C.digital y = i}) (h : ρ < δ)
    (z : Vec k) (t : Within ρ (C.analog x) z) :
    Within ε x (C.decode i z) := by
  rw [within_dist u]
  apply le_of_forall_pos_le_add
  intro τ pt
  have a : 0 < L := zero_lt_one.trans_le l
  obtain ⟨y,⟨hy,q⟩,ty⟩ := Metric.mem_closure_iff.mp e (min τ ((δ-ρ)/L))
    (lt_min pt (div_pos (sub_pos.mpr h) a))
  have j : L * dist x y < δ-ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ a).mp (lt_min_iff.mp ty).2
  have b := C.lip v (s hy) dist_nonneg ((within_dist dist_nonneg).mpr (le_refl (dist x y)))
  have o : Within δ (C.analog y) z := by
    intro m
    obtain ⟨b₁,b₂⟩ := b m
    obtain ⟨t₁,t₂⟩ := t m
    constructor <;> linarith
  have c := g y hy z o
  rw [q,within_dist u] at c
  exact (dist_triangle x y _).trans (by linarith [(lt_min_iff.mp ty).1])

theorem extend_dense (c : Legal C) (l : 1 ≤ L) (u : 0 ≤ ε)
    (s : S ⊆ unitBox r) (d : unitBox r ⊆ closure S) (g : ∀ x ∈ S, C.Good ε δ x) :
    ∃ A : RealCode r k M L, Legal A ∧ A.analog = C.analog ∧ A.decode = C.decode ∧
      ∀ ρ, 0 ≤ ρ → ρ < δ → Entire A ε ρ := by
  let D (i : Fin M) := closure {y | y ∈ S ∧ C.digital y = i}
  have z : ∀ i, IsClosed (D i) := fun _ => isClosed_closure
  have kx : S ⊆ ⋃ i, D i :=
    fun x hx => Set.mem_iUnion.mpr ⟨C.digital x,subset_closure ⟨hx,rfl⟩⟩
  have cov := d.trans (closure_minimal kx (isClosed_iUnion_of_finite z))
  haveI : Nonempty (Fin M) := ⟨C.digital 0⟩
  obtain ⟨f,w,e⟩ := Query.label_exists D (fun i => (z i).measurableSet)
  let pick := (Fintype.equivFin (Fin M)).symm ∘ f
  have b : Measurable pick := (show Measurable (Fintype.equivFin (Fin M)).symm
    from Measurable.of_discrete).comp w
  refine ⟨{ C with digital := pick },⟨b,c.decode⟩,rfl,rfl,fun _ _ h x v y t => ?_⟩
  exact closure_tag l u s g v (e x (Set.mem_iUnion.mp (cov v))) h y t

theorem Pass.extend_zero (c : Pass C (uniform r) ε δ 0) (l : 1 ≤ L) (u : 0 ≤ ε) :
    ∃ A : RealCode r k M L, Legal A ∧ A.analog = C.analog ∧ A.decode = C.decode ∧
      ∀ ρ, 0 ≤ ρ → ρ < δ → Entire A ε ρ := by
  obtain ⟨b,E,h,v,g⟩ := c
  exact extend_dense b l u Set.diff_subset (uniform_dense h v) (fun x hx => g x hx.1 hx.2)

theorem smaller_closed_noise (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (w : 0 ≤ ρ) (h : ρ < δ) :
    Mall r k L ε ρ ≤ Mp r k L ε δ 0 := by
  obtain ⟨_,q⟩ := Mp_attained r k δ l u v (le_refl 0) _ (uniform_prior r)
  obtain ⟨A,b,_,_,e⟩ := q.extend_zero l u.le
  exact min_le_code (show AllPoints r k L ε ρ _ from ⟨A,b,e ρ w h⟩)

end
end Channel

