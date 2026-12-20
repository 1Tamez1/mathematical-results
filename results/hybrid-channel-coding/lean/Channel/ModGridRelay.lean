import Channel.ModInsert
import Channel.ScalarStable

/-! A passage from any scalar test to the normalized volume prior,
paying for the change of noise with one residue. -/
namespace Channel.Modulus.Mesh
open Presentation.Mesh MeasureTheory Regular
open scoped Classical
noncomputable section

variable {n r M : ℕ} {a ε δ p : ℝ} {ω : ℝ → ℝ} {C : Code r M ω}

def coarse (C : Code r M ω) (n : ℕ) (s : Shape ω) (a δ : ℝ) :
    Code r (M*toll a δ) ω where
  analog := C.analog
  bounded := C.bounded
  control := C.control
  digital x := tagged C a δ (pixel n x)
  decode j z := Query.clip (retable C a δ j (reading a z))
  tag := by
    have v : Measurable (residue a δ) := Measurable.of_discrete
    have u : Measurable (serial M a δ) := Measurable.of_discrete
    exact (u.comp (C.tag.prodMk (v.comp ((clean_borel s C).div_const δ).nat_floor))).comp
      (pixel_borel n r)
  table := Query.clip_meas.comp (table_borel a (retable C a δ))

lemma relay (C : Code r M ω) (d : 0 < δ) (e : δ ≤ a)
    {x : Vec r} (v : Cube x) (q : C.Good ε δ x) {z : Vec 1}
    (h : Within (a+a) (C.analog x) z) :
    Within ε x (retable C a δ (tagged C a δ x) (reading a z)) := by
  let i := reading a z 0
  let j := ⌊C.analog x 0/δ⌋₊
  obtain ⟨u,w⟩ := rounded d (C.bounded v 0).1
  have t : consistent a δ (residue a δ j) i j := by
    obtain ⟨l,g⟩ := reading_range (d.trans_le e) z 0
    obtain ⟨y,k⟩ := h 0
    refine ⟨rfl,?_,?_⟩ <;> unfold i j <;> linarith
  have f := restore_eq d e t
  simp only [retable,tagged,clean_at C v,Equiv.symm_apply_apply]
  change Within ε x (C.decode _ (fun _ => (restore a δ (residue a δ j) i:ℝ)*δ))
  rw [f]
  apply q
  intro l
  have z0 : l = 0 := Subsingleton.elim _ _
  rw [z0]
  dsimp only [j]
  exact ⟨w.le,u.trans (le_add_of_nonneg_right d.le)⟩

lemma drift (C : Code r M ω) (s : Shape ω) (d : 0 < δ) {x y : Vec r}
    (v : Cube x) (w : Cube y) (t : dist x y ≤ space n) :
    Within (burst n ω δ) (C.analog x) (C.analog y) := by
  apply (within_dist (d.le.trans (le_max_left _ _))).mpr
  exact (le_min (cube_dist (C.bounded v) (C.bounded w))
    (((within_dist (s.nonneg v w)).mp (C.control v w)).trans
      (s.mono ⟨dist_nonneg,cube_dist v w⟩ ⟨(space_pos n).le,space_le n⟩ t))).trans
      (le_max_right _ _)

theorem grid_to_uniform (s : Shape ω) (d : 0 < δ) (u : 0 < ε)
    (g : Pass C (grid n r) ε δ p) :
    Pass (coarse C n s (burst n ω δ) δ) (uniform r) (min 1 (2 * tol n ε))
      (burst n ω δ) p := by
  obtain ⟨E,b,t,f⟩ := g
  refine ⟨(tiled n Eᶜ)ᶜ,(tiled_borel _ _).compl,(tiled_failure n b).trans_le t,?_⟩
  intro x hx a z hz
  obtain ⟨v,q,w⟩ := tiled_close (Set.notMem_compl_iff.mp a)
  have y := (drift C s d hx v w).flip.triangle hz.flip
  have near := relay C d (le_max_left _ _) v (f _ v q) y
  have i : 0 < tol n ε := u.trans_le (le_max_left _ _)
  apply (within_dist (le_min zero_le_one (by positivity))).mpr
  refine (Query.clip_near hx _).trans (min_le_min le_rfl ?_)
  rw [two_mul]
  exact (dist_triangle _ (pixel n x) _).trans (add_le_add
    (w.trans (le_max_right _ _)) (((within_dist u.le).mp near).trans (le_max_left _ _)))

end
end Channel.Modulus.Mesh
