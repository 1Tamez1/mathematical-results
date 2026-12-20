import Channel.GridWire
import Channel.FiniteCleanup

/-! Exact finite reformulation of the test. A conflict at equality in
the signal bound requires a common reconstruction. Digital labels never
relax the sensitivity inequalities, even on exceptional vertices. -/
namespace Channel.Sample
open Presentation.Mesh MeasureTheory Regular
open scoped Classical
noncomputable section

variable {n r k M : ℕ} {L ε δ p : ℝ} {x y : Vec k}

/-- Each entry of the signal is indexed only by a vertex and an output axis. -/
def Feasible (f : Point n r → Vec k) (tag : Point n r → Fin M) (E : Finset (Point n r))
    (L ε δ p : ℝ) :=
  fraction n r E.card ≤ p ∧ (∀ i, Cube (f i)) ∧
  (∀ i j, Within (L * dist (sample i) (sample j)) (f i) (f j)) ∧
  ∀ i, i ∉ E → ∀ j, j ∉ E → tag i = tag j → Within (δ+δ) (f i) (f j) →
    Within (ε+ε) (sample i) (sample j)

def Patterns (n r k M : ℕ) (L ε δ p : ℝ) :=
  ∃ (f : Point n r → Vec k) (tag : Point n r → Fin M) (E : Finset (Point n r)), Feasible f tag E L ε δ p

lemma common (h : Within (δ+δ) x y) : ∃ z, Within δ x z ∧ Within δ y z := by
  refine ⟨fun i => (x i + y i)/2,?_,?_⟩ <;>
    intro i <;> constructor <;> linarith [(h i).1,(h i).2]

theorem extract (w : Trial n r k L ε δ p M) : Patterns n r k M L ε δ p := by
  obtain ⟨F,c⟩ := w
  obtain ⟨E,b,g⟩ := c.grid_reliable
  refine ⟨F.analog ∘ sample,F.digital ∘ sample,E,b,
    fun i => F.bounded (sample_cube i),fun i j => F.lip (sample_cube i) (sample_cube j)
      dist_nonneg ((within_dist dist_nonneg).mpr le_rfl),?_⟩
  intro i hi j hj eq t
  obtain ⟨z,u,v⟩ := common t
  have a := g i hi z u
  change F.digital (sample i) = F.digital (sample j) at eq
  rw [eq] at a
  exact a.triangle (g j hj z v)

/-- A finite family of closed sup norm balls with pairwise intersection
has a common point. Empty candidate lists are allowed. -/
lemma common_center {ι : Type} [Fintype ι] (v : ι → Vec r)
    (S : ι → Prop) (h : ∀ i, S i → ∀ j, S j → Within (ε+ε) (v i) (v j)) :
    ∃ z, ∀ i, S i → Within ε (v i) z := by
  let T (a : Fin r) := (fun j => v j a - ε) '' {i | S i}
  have b (a) : BddAbove (T a) :=
    ((Set.toFinite {i | S i}).image _).bddAbove
  refine ⟨fun a => sSup (T a),?_⟩
  intro i hi a
  have m : v i a - ε ∈ T a := ⟨i,hi,rfl⟩
  refine ⟨sub_le_iff_le_add.mp (le_csSup (b a) m),csSup_le ⟨_,m⟩ ?_⟩
  rintro _ ⟨j,hj,rfl⟩
  linarith [(h j hj i hi a).1]

theorem realize {f : Point n r → Vec k} {tag : Point n r → Fin M} {E : Finset (Point n r)}
    (l : 0 ≤ L) (d : 0 ≤ δ) (w : Feasible f tag E L ε δ p) :
    Trial n r k L ε δ p M := by
  obtain ⟨b,ran,lip,conf⟩ := w
  let idx := Function.invFun (sample (n:=n) (r:=r))
  have inv : ∀ i, idx (sample i) = i := Function.leftInverse_invFun sample_inj
  have bound : ∀ x ∈ points n r, Cube (f (idx x)) := by
    rintro _ ⟨i,rfl⟩
    exact ran _
  have speed : ∀ x ∈ points n r, ∀ y ∈ points n r, ∀ t, 0 ≤ t → Within t x y →
      Within (L*t) (f (idx x)) (f (idx y)) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ t u v
    rw [inv,inv]
    exact (within_dist (mul_nonneg l u)).mpr
      (((within_dist (mul_nonneg l dist_nonneg)).mp (lip i j)).trans
        (mul_le_mul_of_nonneg_left ((within_dist u).mp v) l))
  obtain ⟨W,a⟩ := wire_extend (n:=n) l _ bound speed
  let S (c : Fin M) (z : Vec k) (i : Point n r) :=
    i ∉ E ∧ tag i = c ∧ Within δ (f i) z
  have order (c z) : ∀ i, S c z i → ∀ j, S c z j → Within (ε+ε) (sample i) (sample j) :=
    fun i u j v => conf i u.1 j v.1 (u.2.1.trans v.2.1.symm) (u.2.2.triangle v.2.2)
  choose table fit using fun c z => common_center sample (S c z) (order c z)
  let A : RealCode r k M L := {
    analog := W.send, bounded := fun v => W.bound v, lip := fun u v => W.speed u v
    digital := tag ∘ idx, decode := table }
  apply (finite_test_iff d).mpr
  refine ⟨A,E,b,?_⟩
  intro i hi z hz
  change Within δ (W.send (sample i)) z at hz
  rw [a _ (member i),inv] at hz
  change Within ε (sample i) (table (tag (idx (sample i))) z)
  rw [inv]
  exact fit _ _ i ⟨hi,rfl,hz⟩

theorem finite_iff (n r k M : ℕ) (l : 0 ≤ L) (d : 0 ≤ δ) (ε p : ℝ) :
    Trial n r k L ε δ p M ↔ Patterns n r k M L ε δ p := by
  refine ⟨extract,?_⟩
  rintro ⟨f,tag,E,h⟩
  exact realize l d h

end
end Channel.Sample
