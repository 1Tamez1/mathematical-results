import Channel.AllTests
import Channel.TheoremEight

/-! A finite synthetic test on a single side fiber. The slice is fixed
before all channel parameters. Its sample size is independent of the risk. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {d s m r k B M n H : ℕ} {P : Problem d s m} {L ε δ p C J : ℝ}

def Shared (P : Problem d s m) (k : ℕ) (L ε δ p : ℝ) (M H : ℕ) :=
  0 < H ∧ ∃ (F : Fin H → Code P k M L) (E : Fin H → Set (Vec d)),
    (∀ i, MeasurableSet (E i)) ∧
    (∀ i x, x ∈ P.domain → x ∉ E i → (F i).Good ε δ x) ∧
    ∀ x ∈ P.domain, hits E x ≤ p * H

lemma Shared.worst (w : Shared P k L ε δ p M H) :
    Worst P k L ε δ p M := by
  obtain ⟨u,F,E,b,g,q⟩ := w
  intro ν law
  haveI := law.1
  haveI : Nonempty (Fin H) := ⟨⟨0,u⟩⟩
  obtain ⟨i,v⟩ := select_set (μ:=ν) (p:=p) b
    (law.2.mono fun x hx => by rw [Fintype.card_fin]; exact q x hx)
  exact ⟨F i,E i,b i,v,g i⟩

lemma Chart.shared (A : Chart P r B C) (l : 0 ≤ L) (c : 0 < C) (u : 0 ≤ ε)
    (w : Channel.Shared r k L (ε/C) δ p M H) :
    Shared P k L ε δ p (B*M) H := by
  obtain ⟨v,F,E,b,e,g,q⟩ := w
  exact ⟨v,fun i => A.code (F i) l (b i),fun i => A.feature ⁻¹' E i,
    fun i => A.feature_meas (e i),
    fun i x hx z => A.good (F i) l (b i) c u hx (g i _ (A.mem x hx) z),
    fun x hx => q _ (A.mem x hx)⟩

namespace Slice

variable (V : Slice P r J)

def sites (n : ℕ) (i : Point n r) := V.point (sample i)

lemma sites_inj (n : ℕ) : Function.Injective (V.sites n) := by
  have t (x : Point n r) : sample x = V.read (P.value (V.sites n x)) := by
    have e := V.correct _ (sample_cube x) (P.value (V.sites n x))
    rw [sites,dist_self,mul_zero] at e
    exact dist_le_zero.mp e
  intro x y g
  exact sample_inj ((t x).trans ((congrArg (V.read ∘ P.value) g).trans (t y).symm))

lemma sites_side (i : Point n r) :
    V.sites n i ∈ P.domain ∧ P.side (V.sites n i) = V.fixed :=
  ⟨V.inside _ (sample_cube i),V.constant _ (sample_cube i)⟩

lemma sites_measure {E : Set (Vec d)} (e : MeasurableSet E) (n : ℕ) :
    (V.law (Channel.grid n r)).real E =
      fraction n r (univ.filter (fun i => V.sites n i ∈ E)).card := by
  rw [law,← prob_event V.point_meas e,grid_rate n (V.point_meas e)]
  rfl

def synthetic (k : ℕ) (L ε δ : ℝ) :=
  V.law (Channel.grid (meshN k L (min 1 (J*ε)) δ) r)

lemma synthetic_prior (k : ℕ) (L ε δ : ℝ) :
    Prior P (V.synthetic k L ε δ) :=
  V.prior (grid_prior _ _)

end Slice

theorem finite_test (A : Chart P r B C) (V : Slice P r J) (c : 1 ≤ C) (j : 1 ≤ J)
    (k : ℕ) (h : Admissible L ε δ p) (e : 0 < δ) :
    let D := cost r B (smallCost r k) C J
    let T := riskPrice r k (1/ε) L δ p
    Order (Fixed P (V.synthetic k L ε δ) k L ε δ p) T D ∧
    Order (fun M => ∃ H, Shared P k L ε δ p M H ∧ p*H ≤ smallCost r k) T D := by
  have l := zero_le_one.trans h.slope
  have z := zero_le_one.trans (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p)
  have f := risk_scalable r k l h.noise h.risk
  have down (t : ℝ) (u : 0 < t) (v : t ≤ 1) :=
    (test_scales r k (shifted h u v) e).grow
      (zero_le_one.trans (risk_one r k ((one_le_div u).mpr v) L δ p)) (small_factor r k)
  have up (t : ℝ) (u : 0 < t) (v : t ≤ 1) :=
    finite_orders r k (shifted h u v) (Or.inl e)
  have restrict (M : ℕ) (q : Fixed P (V.synthetic k L ε δ) k L ε δ p M) :
      Test r k L (min 1 (J*ε)) δ p M := by
    obtain ⟨G,g⟩ := q
    exact ⟨_,V.passes G l (zero_le_one.trans j) h.acc.le g⟩
  let U := fun t M => ∃ H, Channel.Shared r k L t δ p M H ∧ p*H ≤ smallCost r k
  let S := fun M => ∃ H, Shared P k L ε δ p M H ∧ p*H ≤ smallCost r k
  have build (M) (q : U (ε/C) M) : S (B*M) := by
    obtain ⟨H,g,w⟩ := q
    exact ⟨H,A.shared l (zero_lt_one.trans_le c) h.acc.le g,w⟩
  have fix (M) (a : S M) : Fixed P (V.synthetic k L ε δ) k L ε δ p M := by
    obtain ⟨H,g,_⟩ := a
    exact g.worst _ (V.synthetic_prior _ _ _ _)
  constructor
  · exact transport (F:=fun t => Test r k L t δ p) (F':=U) f z h.acc h.coarse
      (small_one r k) c j down up restrict (fun _ q => fix _ (build _ q))
  exact transport (F:=fun t => Test r k L t δ p) (F':=U) f z h.acc h.coarse
    (small_one r k) c j down up (fun _ q => restrict _ (fix _ q)) build

theorem Pieces.finite_test (D : Pieces P ι) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ V : Slice P D.rank J, ∀ k : ℕ, ∃ K : ℝ, 1 ≤ K ∧
      ∀ L ε δ p : ℝ, Admissible L ε δ p → 0 < δ →
        Prior P (V.synthetic k L ε δ) ∧
        ∀ M, Fixed P (V.synthetic k L ε δ) k L ε δ p M →
          ∃ U H, Shared P k L ε δ p U H ∧ p*H ≤ smallCost D.rank k ∧
            Worst P k L ε δ p U ∧ (U:ℝ) ≤ K*M := by
  obtain ⟨C,c,⟨A⟩⟩ := D.chart
  obtain ⟨J,j,⟨V⟩⟩ := D.slice
  refine ⟨J,j,V,fun k => ?_⟩
  let W := cost D.rank (Fintype.card ι) (smallCost D.rank k) C J
  have v : 1 ≤ W := cost_one _ _ _ _ _
  refine ⟨W*W,one_le_mul_of_one_le_of_one_le v v,fun L ε δ p h e =>
    ⟨V.synthetic_prior _ _ _ _,fun M g => ?_⟩⟩
  have a := Query.finite_test A V c j k h e
  have q := a.1.1 M g
  obtain ⟨U,⟨H,z,y⟩,b⟩ := a.2.2
  exact ⟨U,H,z,y,z.worst,by
    rw [mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left q (zero_le_one.trans v))⟩

end
end Channel.Query
