import Channel.PinReading
import Channel.FaceTest
import Channel.ExactGrid
import Channel.Tiles

/-! A legal code whose actual failure set on the closed cube is
non-Borel. The entire failure set can lie in a single null face.
No signal, message or decoder uses a nonmeasurable choice at run time. -/
namespace Channel.Failure
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {ε δ L : ℝ} {M k r : ℕ} {a : Vec r → Fin M} {G : Fin M → Vec r}
    {T : Set (ℝ × ℝ)}

def trick (p : 0 < r) (h : 3 ≤ k) (l : 1 ≤ L) (δ : ℝ)
    (a : Vec r → Fin M) (G : Fin M → Vec r) (T : Set (ℝ × ℝ)) :
    RealCode r k M L where
  analog := wire k p
  bounded := fun u => wire_bounds u _ _
  lip := by
    intro x y w _ _ f v i
    have e := wire_diff f v k p i
    have g := le_mul_of_one_le_left f l
    exact ⟨e.1.trans (add_le_add le_rfl g),e.2.trans (add_le_add le_rfl g)⟩
  digital := a
  decode i y := if y ∈ hit h δ T then 1 else G i

lemma trick_legal (p : 0 < r) (h : 3 ≤ k) (l : 1 ≤ L) (δ : ℝ)
    (b : Measurable a) (G : Fin M → Vec r) (v : MeasurableSet T) :
    Legal (trick p h l δ a G T) := by
  refine ⟨b,?_⟩
  apply measurable_from_prod_countable_right
  intro i
  exact (measurable_const (a:=(1:Vec r))).ite (hit_meas h δ v) (measurable_const (a:=G i))

lemma detect (p : 0 < r) (h : 3 ≤ k) (l : 1 ≤ L) (e : ε < 1)
    {x : Vec r} (u : Cube x) (g : Within ε x (G (a x)))
    (f : ∀ z ∈ T, z.1 ∈ Icc 0 ((1-ε)/2) ∧ z.2 ∈ Icc 0 δ) :
    x ∈ actual (trick p h l δ a G T) ε δ ↔
      gate x = 0 ∧ x (first p) ∈ Prod.fst '' T := by
  constructor
  · rintro ⟨_,n⟩
    change ¬ ∀ z, Within δ (wire k p x) z →
      Within ε x (if z ∈ hit h δ T then 1 else G (a x)) at n
    push_neg at n
    obtain ⟨z,t,b⟩ := n
    have v : z ∈ hit h δ T := by_contra fun m =>
      b (by rw [if_neg m]; exact g)
    obtain ⟨y,w⟩ := pin h p u t v
    exact ⟨y,_,w,rfl⟩
  rintro ⟨q,⟨t,b⟩,v,r⟩
  change t = x (first p) at r
  subst t
  obtain ⟨w,z⟩ := f _ v
  obtain ⟨y,i,j⟩ := reach h p q v z
  refine ⟨u,fun c => ?_⟩
  have B := (c y i (first p)).2
  change (if y ∈ hit h δ T then (1 : Vec r) else G (a x)) (first p) ≤ x (first p)+ε at B
  rw [if_pos j,Pi.one_apply] at B
  have A : x (first p) ≤ (1-ε)/2 := w.2
  linarith

lemma exact_failure (p : 0 < r) (h : 3 ≤ k) (l : 1 ≤ L) (e : ε < 1)
    (g : ∀ x, Cube x → Within ε x (G (a x)))
    (f : ∀ z ∈ T, z.1 ∈ Icc 0 ((1-ε)/2) ∧ z.2 ∈ Icc 0 δ) :
    actual (trick p h l δ a G T) ε δ =
      {x | Cube x ∧ gate x = 0 ∧ x (first p) ∈ Prod.fst '' T} := by
  ext x
  exact ⟨fun H => ⟨H.1,(detect p h l e H.1 (g x H.1) f).mp H⟩,
    fun H => (detect p h l e H.1 (g x H.1) f).mpr H.2⟩

def line (p : 0 < r) (x : ℝ) : Vec r := fun i => if i = first p then x else 0

lemma line_meas (p : 0 < r) : Measurable (line p) := by
  apply measurable_pi_lambda
  intro i
  unfold line
  split <;> first | exact measurable_id | exact measurable_const

lemma line_zero (p : 0 < r) (x : ℝ) : gate (line p x) = 0 := by
  unfold gate
  split
  · simp [line,first,Fin.ext_iff]
  rfl

lemma recover_section (p : 0 < r) (u : 0 < ε)
    (b : ∀ z ∈ T, z.1 ∈ Icc 0 ((1-ε)/2) ∧ z.2 ∈ Icc 0 δ) :
    line p ⁻¹' {x | Cube x ∧ gate x = 0 ∧ x (first p) ∈ Prod.fst '' T} =
    Prod.fst '' T := by
  ext t
  constructor
  · rintro ⟨_,_,a⟩
    simpa [line] using a
  intro v
  have h : t ∈ Icc 0 ((1-ε)/2) := by
    obtain ⟨z,e,rfl⟩ := v
    exact (b _ e).1
  refine ⟨fun i => ?_,line_zero _ _,by simpa [line] using v⟩
  unfold line
  split
  · exact ⟨h.1,by linarith [h.2]⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma gate_null (b : 1 < r) : uniform r {x : Vec r | gate x = 0} = 0 := by
  have z : volume {x : Vec r | gate x = 0} = 0 := by
    simp only [gate,dif_pos b]
    exact Measure.pi_hyperplane (fun _ : Fin r => (volume : Measure ℝ)) _ _
  have b : uniform r {x : Vec r | gate x = 0} ≤ volume {x : Vec r | gate x = 0} :=
    Measure.restrict_le_self _
  exact le_antisymm (b.trans z.le) bot_le

lemma encode_projection (p : 0 < r) (h : 3 ≤ k) (l : 1 ≤ L) (u : 0 < ε) (e : ε < 1)
    (m : MeasurableSet T) (b : ∀ z ∈ T, z.1 ∈ Icc 0 ((1-ε)/2) ∧ z.2 ∈ Icc 0 δ)
    (v : ¬ MeasurableSet (Prod.fst '' T)) :
    ∃ C : RealCode r k (Digital.count r ε) L, Legal C ∧
      (∀ i y, Cube (C.decode i y)) ∧ ¬ MeasurableSet (actual C ε δ) ∧
      actual C ε δ = {x | Cube x ∧ gate x = 0 ∧ x (first p) ∈ Prod.fst '' T} := by
  obtain ⟨a,G,w,j⟩ := Digital.labels r u
  let R := Query.clip ∘ G
  have J (x : Vec r) (v : Cube x) : Within ε x (R (a x)) :=
    (within_dist u.le).mpr ((Query.clip_near v _).trans ((min_le_right _ _).trans
      ((within_dist u.le).mp (j x v))))
  have g := trick_legal p h l δ w R m
  have t := exact_failure p h l e J b
  refine ⟨_,g,?_,fun q => v ?_,t⟩
  · intro i y
    change Cube (if y ∈ hit h δ T then (1:Vec r) else R i)
    split
    · exact fun _ => ⟨zero_le_one,le_rfl⟩
    exact Query.clip_cube _
  · rw [← recover_section p u b,← t]
    exact line_meas p q

theorem counterexample (p : 0 < r) (h : 3 ≤ k) (l : 1 ≤ L) (u : 0 < ε) (e : ε < 1)
    (d : 0 < δ) :
    ∃ C : RealCode r k (Digital.count r ε) L, Legal C ∧
      (∀ i y, Cube (C.decode i y)) ∧ ¬ MeasurableSet (actual C ε δ) ∧
      (1 < r → Pass C (uniform r) ε δ 0) := by
  obtain ⟨T,m,b,v⟩ := rectangle (by linarith : 0 < (1-ε)/2) d
  obtain ⟨C,g,a,w,t⟩ := encode_projection p h l u e m b v
  refine ⟨C,g,a,w,fun f => ?_⟩
  haveI := (uniform_prior r).1
  apply outer_iff.mpr
  rw [t]
  have z := measure_mono_null (μ:=uniform r)
    (show {x | Cube x ∧ gate x = 0 ∧ x (first p) ∈ Prod.fst '' T} ⊆ {x | gate x = 0}
      from fun _ h => h.2.1) (gate_null f)
  exact ⟨g,by rw [Measure.real,z,ENNReal.toReal_zero]⟩

end
end Channel.Failure
