import Channel.DirectMove
import Channel.InfiniteOverlap

/-! A direct cubical proof of the separate-mesh inequality. It shares
the target projections, homotopies and randomized row counts with the
tuple proof, and has independent source estimates and overlap. -/
namespace Channel.Cubical
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap
open scoped Classical
noncomputable section

variable {n r k m d b : ℕ} {Y : Type} {S : Cells Y} {a : ℝ} {F : Y → Form n r}
  {P H : ℕ → Y → Finset Y} {g D : ℕ → ℝ} {β : Y → ℝ} {R : ℕ → ℕ}

def allowance (r k : ℕ) := 1 + 2*(r:ℝ)*(k+1)

def constant (r k : ℕ) := ((↑(2*k:ℕ):ℝ)+1)^k * allowance r k

lemma balance (r k : ℕ) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) :
    a + b + 2*(r:ℝ)*(k*a+b) ≤ allowance r k * (a+b) := by
  rw [allowance]
  apply sub_nonneg.mp
  rw [show (1+2*(r:ℝ)*(k+1))*(a+b)-(a+b+2*r*(k*a+b)) = 2*r*(a+k*b) by ring]
  positivity

lemma Map.estimate [Fintype Y] (p : Map S F) (h : Motion S P H)
    (e : MeshSize S P H (fun i => (R i:ℝ)) k) (t : Depth S k) (q : Degree S (2*k))
    (u : ∀ i, 0 ≤ g i) (v : ∀ z, 0 ≤ β z) (z : 0 ≤ a) (w : Light k g (fun i => (R i:ℝ)) a)
    (b : ∀ y, boxNorm n r (S.dim y) (F y) ≤ Presentation.Mesh.price S g β y) :
    1 ≤ constant r k * (a + spent S P H β) := by
  have pos := spent_nonneg S P H v
  have f : Bounded S (changed S P H F) (allowance r k * (a + spent S P H β)) := by
    intro y
    refine (change_price h e.toSteps b y).trans ?_
    exact (add_le_add (e.projection t u w v y) (mul_le_mul_of_nonneg_left
      (e.sweep t u z w v y) (by positivity))).trans (balance r k z pos)
  rw [constant,mul_assoc]
  exact (p.move h).lower (fun y a => ((t y).not_gt a).elim) f q (by unfold allowance; positivity)

theorem direct {f : Box n r → Box m k → Bit} {β : Box m k → ℝ}
    (c : Chain f) (e : Bounds f g β)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (p : ByDegree (grid m k) β D)
    (sc : Scales R b) (pb : 0 < b) :
    1 ≤ constant r k * (uniformCost k g R + errorCost m k D R) := by
  letI : Nonempty (Fin b) := ⟨⟨0,pb⟩⟩
  let d := grids m sc k
  have v : 0 ≤ uniformCost k g R :=
    sum_nonneg fun i _ => mul_nonneg (hg i) (by positivity)
  obtain ⟨u,t⟩ := (d.sparse sc.pos).cheap hb
  have h := (of_chain c).estimate (d.law u) ((d.count u).mesh sc.mono)
    (grid_depth _ _) (grid_degree _ _) hg hb v (sum_light hg) e
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (t.trans (sum_limit (grid_depth m k) p)))
    (by unfold constant allowance; positivity))

open Channel.Lattice in
theorem nested {o : Origin k} {T : ℝ} {f : Box n r → Cell k → Bit}
    {W : Finset (Cell k)} {β : Cell k → ℝ} (c : Lattice.Chain f W) (w : Lattice.Bounded f o T)
    (e : ∀ y, boxNorm n r (dim y) (fun a => f a y) ≤ g (dim y) + β y)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (h : Budget β D)
    (sc : Scales R b) (pb : 0 < b) :
    1 ≤ constant r k * (uniformCost k g R + errorCost ⌊T⌋₊ k D R) := by
  refine direct (trim_chain c w) ?_ hg (fun _ => hb _) (trim_budget h o ⌊T⌋₊) sc pb
  intro y
  have q := e (place ⌊T⌋₊ o y)
  rw [place_dim] at q
  exact q

open Channel.Lattice in
theorem theorem_three {o : Origin k} {T : ℝ} {f : Box n r → Cell k → Bit}
    {W : Finset (Cell k)} {β : Cell k → ℝ} (c : Lattice.Chain f W) (w : Lattice.Bounded f o T)
    (u : 1 ≤ T) (e : ∀ y, boxNorm n r (dim y) (fun a => f a y) ≤ g (dim y) + β y)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (h : Budget β D)
    {l : ℕ → ℕ} (a : Monotone l) (z : l 0 = 0) :
    1 ≤ constant r k * (uniformCost k g (dyadic k l) + errors k D (dyadic k l) (4*k*T)) := by
  have hn := budget_nonneg (fun _ => hb _) (trim_budget h o ⌊T⌋₊)
  refine (Cubical.nested c w e hg hb h (dyadic_scales k a z) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (exact_cutoff hn (Nat.floor_le
    (zero_le_one.trans u)))) (by unfold constant allowance; positivity)

end
end Channel.Cubical
