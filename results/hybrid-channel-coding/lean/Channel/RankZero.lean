import Channel.RankSlice

/-! At rank zero a continuous function of the exact side value suffices.
We give a Borel extension and a one-message code even with no analog outputs. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d s m k M : ℕ} {P : Problem d s m} {L ε δ p : ℝ}

lemma Pieces.fiber_constant (D : Pieces P ι) (h : D.rank = 0)
    {x y : Vec d} (u : x ∈ P.domain) (v : y ∈ P.domain) (e : P.side x = P.side y) :
    P.value x = P.value y := by
  let S := P.domain ∩ {z | P.side z = P.side x}
  have c : Convex ℝ S := by
    refine D.convex.inter ?_
    intro z hz t ht a b _ _ q
    change P.side z = P.side x at hz
    change P.side t = P.side x at ht
    change P.side (a • z + b • t) = P.side x
    rw [map_add,map_smul,map_smul,hz,ht,← add_smul,q,one_smul]
  have pc := c.isPreconnected.image P.value (D.continuous.mono Set.inter_subset_left)
  have f (i) : D.residual i = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((D.dims i).trans_eq h))
  have g : ∀ i, ∀ z ∈ D.residual i, (0 : Vec m →ₗ[ℝ] Vec 0) z = 0 → z = 0 := by
    intro i z hz _
    rwa [f i,Submodule.mem_bot] at hz
  choose A a b using D.factors _ g
  have fs : (P.value '' S).Finite := by
    refine (Set.finite_range (fun i => A i (P.side x,0) + a i)).subset ?_
    rintro _ ⟨z,⟨hz,t⟩,rfl⟩
    change P.side z = P.side x at t
    obtain ⟨i,w⟩ := D.cover z hz
    exact ⟨i,by rw [b i z w,t]; rfl⟩
  by_contra ne
  exact fs.not_infinite (pc.infinite_of_nontrivial
    ⟨_,⟨x,⟨u,rfl⟩,rfl⟩,_,⟨y,⟨v,e.symm⟩,rfl⟩,ne⟩)

theorem Pieces.side_only (D : Pieces P ι) (h : D.rank = 0) :
    ∃ G : Vec s → Vec m, Measurable G ∧ ContinuousOn G (P.side '' P.domain) ∧
       ∀ x ∈ P.domain, G (P.side x) = P.value x := by
  let S := P.side '' P.domain
  let F (z : Vec s) := if u : z ∈ S then P.value u.choose else 0
  have eq (x) (hx : x ∈ P.domain) : F (P.side x) = P.value x := by
    have u : P.side x ∈ S := ⟨x,hx,rfl⟩
    unfold F
    rw [dif_pos u]
    exact D.fiber_constant h u.choose_spec.1 hx u.choose_spec.2
  have pc := P.side.continuous_of_finiteDimensional
  have cont : ContinuousOn F S := by
    apply continuousOn_iff_isClosed.mpr
    intro T ht
    have v := D.continuous.preimage_isClosed_of_isClosed P.compact.isClosed ht
    have cs := P.compact.of_isClosed_subset v Set.inter_subset_left
    refine ⟨P.side '' (P.domain ∩ P.value ⁻¹' T),(cs.image pc).isClosed,Set.ext ?_⟩
    intro z
    constructor
    · rintro ⟨a,u⟩
      refine ⟨?_,u⟩
      obtain ⟨x,hx,rfl⟩ := u
      exact ⟨x,⟨hx,by simpa only [Set.mem_preimage,eq x hx] using a⟩,rfl⟩
    rintro ⟨⟨x,⟨hx,vx⟩,rfl⟩,u⟩
    exact ⟨by simpa only [Set.mem_preimage,eq x hx] using vx,u⟩
  let G := S.piecewise F (fun _ => 0)
  have l : Set.EqOn G F S := fun _ u => Set.piecewise_eq_of_mem _ _ _ u
  refine ⟨G,cont.measurable_piecewise continuousOn_const (P.compact.image pc).isClosed.measurableSet,
    cont.congr l,fun x hx => ?_⟩
  exact (l (show P.side x ∈ S from ⟨x,hx,rfl⟩)).trans (eq x hx)

lemma Code.one (A : Code P k M L) : (1:ℝ) ≤ M := by
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Fin.pos (A.digital 0))))

lemma AllPoints.worst (v : AllPoints P k L ε δ M) (q : 0 ≤ p) :
    Worst P k L ε δ p M := by
  obtain ⟨A,h⟩ := v
  exact fun _ _ => ⟨A,∅,MeasurableSet.empty,by simpa using q,fun x u _ => h x u⟩

lemma Worst.one (v : Worst P k L ε δ p M) (a : P.domain.Nonempty) : (1:ℝ) ≤ M := by
  obtain ⟨x,u⟩ := a
  obtain ⟨A,_⟩ := v (Measure.dirac x) ⟨inferInstance,by simpa using u⟩
  exact A.one

theorem Pieces.zero_code (D : Pieces P ι) (h : D.rank = 0) (k : ℕ)
    (l : 0 ≤ L) (u : 0 ≤ ε) (δ : ℝ) :
    AllPoints P k L ε δ 1 ∧ fullSize P k L ε δ = 1 := by
  obtain ⟨G,b,_,g⟩ := D.side_only h
  let A : Code P k 1 L := {
    analog := fun _ => 0
    digital := fun _ => 0
    decode := fun _ y _ => G y
    bounded := fun _ _ _ => ⟨le_rfl,zero_le_one⟩
    speed := fun _ _ _ _ => (dist_self _).trans_le (mul_nonneg l dist_nonneg)
    tag := measurable_const
    table := b.comp (measurable_fst.comp measurable_snd) }
  have w : AllPoints P k L ε δ 1 :=
    ⟨A,fun x hx _ _ => by change dist (P.value x) (G (P.side x)) ≤ ε; rwa [g x hx,dist_self]⟩
  exact ⟨w,single_message w (fun _ z => z.choose.one)⟩

end
end Channel.Query
