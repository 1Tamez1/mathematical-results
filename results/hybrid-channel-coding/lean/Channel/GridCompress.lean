import Channel.GridLower
import Channel.GridWire

/-! On a finite test the new decoder selects a passing candidate. Two
such inputs are either close enough or, below the mesh scale, identical. -/
namespace Channel.Regular
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {n r k B M D : ℕ} {a L ε δ p : ℝ} {C : RealCode r k M L}

def splitTag (k : ℕ) {M D B : ℕ} (h : M ≤ D * B^k) :
    Fin M ↪ (Fin D × (Fin k → Fin B)) :=
  (Fin.castLEEmb h).trans (Fintype.equivFinOfCardEq (by simp)).symm.toEmbedding

lemma precise {x y w : Vec r} (hx : x ∈ points n r) (hy : y ∈ points n r)
    (u : 0 ≤ ε) (g : Within (tol n ε / 3) x w) (h : Within (tol n ε / 3) y w) :
    Within ε x y := by
  have v := g.triangle h
  rcases le_total (space n) ε with b|b
  · rw [tol,max_eq_left b] at v
    intro i
    constructor <;> linarith [(v i).1,(v i).2]
  rw [tol,max_eq_right b] at v
  rw [spacing hx hy v (by linarith [space_pos n])]
  exact Within.self _ u

theorem compress (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 < δ)
    (e : δ ≤ a) (v : a ≤ 1) (g : Trial n r k L (tol n ε/3) a p M)
    (cost : B = 1 ∨ 16*δ*B ≤ a ∧ a ≤ L*space n) (size : M ≤ D*B^k) :
    Trial n r k L ε δ p D := by
  apply (finite_test_iff d.le).mpr
  obtain ⟨C,c⟩ := g
  obtain ⟨U,b,h⟩ := c.grid_reliable
  let A := splitTag k size
  let m (x) := (A (C.digital x)).1
  let tag (x) := (A (C.digital x)).2
  obtain ⟨W,f⟩ := insert_digits C l d e v tag cost
  let candidate (j : Fin D) (z : Vec k) (x : Point n r) :=
    x ∉ U ∧ m (sample x) = j ∧ Within δ (W.send (sample x)) z
  let table (j : Fin D) (z : Vec k) : Vec r :=
    if w : ∃ x, candidate j z x then sample w.choose else 0
  let F : RealCode r k D L := {
    analog := W.send, digital := m, decode := table
    bounded := fun v => W.bound v, lip := fun a b => W.speed a b }
  refine ⟨F,U,b,?_⟩
  intro i hi z hz
  change Within δ (W.send (sample i)) z at hz
  have pass : ∃ x, candidate (m (sample i)) z x := ⟨i,hi,rfl,hz⟩
  change Within ε (sample i) (table (m (sample i)) z)
  unfold table
  rw [dif_pos pass]
  obtain ⟨good,s,t⟩ := pass.choose_spec
  obtain ⟨dig,w,ix,iy⟩ := f _ (member i) _ (member pass.choose) z hz t
  have eq : C.digital (sample pass.choose) = C.digital (sample i) :=
    A.injective (Prod.ext s dig.symm)
  have q := h pass.choose good w iy
  rw [eq] at q
  exact precise (member _) (member _) u (h i hi w ix) q

end
end Channel.Regular
