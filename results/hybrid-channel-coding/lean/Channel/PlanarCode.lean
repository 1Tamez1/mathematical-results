import Channel.ThreeTracks

/-! A one-message code has a bad site on every translated copy of the
routes at the indicated resolution. The closed noise balls are essential
when the two planar values are exactly twice the noise apart. -/
namespace Channel.Planar
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n r : ℕ} {a L ε δ : ℝ} {C : RealCode r 2 1 L} {u : Vec r}

def mesh (L ε δ : ℝ) : ℕ := ⌈6*L*ε/δ⌉₊
abbrev Nodes (n : ℕ) := Fin 3 × Fin 3 × Fin (3*n+1)
def points (r n : ℕ) (ε : ℝ) (i : Nodes n) := site r n (3*ε) i.1 i.2.1 i.2.2.val

lemma mesh_pos (l : 0 < L) (t : 0 < ε) (d : 0 < δ) : 0 < mesh L ε δ :=
  Nat.ceil_pos.mpr (by positivity)

lemma stride (l : 0 < L) (t : 0 < ε) (d : 0 < δ) :
    L*(2*(3*ε)/mesh L ε δ) ≤ δ := by
  have v := Nat.le_ceil (6*L*ε/δ)
  have g : 0 < (mesh L ε δ:ℝ) := by exact_mod_cast mesh_pos l t d
  rw [← mul_div_assoc,div_le_iff₀ g]
  unfold mesh
  linarith [(div_le_iff₀ d).mp v]

lemma in_region (n s : ℕ) (i j : Fin 3) (t : 0 < ε) (e : ε ≤ 1/12)
    (b : u ∈ little 1 r) : u + site r n (3*ε) i j s ∈ little 0 r := by
  apply little_mem.mpr
  intro v
  obtain ⟨g,f⟩ := site_range r n s (by positivity : 0 ≤ 3*ε) i j v
  obtain ⟨l,w⟩ := little_mem.mp b v
  norm_num at w
  rw [Pi.add_apply]
  refine ⟨add_nonneg l g,?_⟩
  norm_num
  linarith

lemma legal_site (n s : ℕ) (i j : Fin 3) (t : 0 < ε) (e : ε ≤ 1/12)
    (b : u ∈ little 1 r) : Cube (u + site r n (3*ε) i j s) :=
  fun v => ⟨(little_mem.mp (in_region n s i j t e b) v).1,by
    simpa using (little_mem.mp (in_region n s i j t e b) v).2.le⟩

lemma translate {x y : Vec r} : Within a (u+x) (u+y) ↔ Within a x y := by
  unfold Within
  simp only [Pi.add_apply,add_assoc,add_le_add_iff_left]

theorem obstruction (C : RealCode r 2 1 L) (v : 3 ≤ r) (l : 0 < L)
    (t : 0 < ε) (e : ε ≤ 1/12) (d : 0 < δ) (b : u ∈ little 1 r) :
    ∃ i : Nodes (mesh L ε δ), ¬ C.Good ε δ (u + points r _ ε i) := by
  let n := mesh L ε δ
  have q : 0 < n := mesh_pos l t d
  let F : Routes := fun i j s => C.analog (u + site r n (3*ε) i j s)
  have small (i j) : Short δ (F i j) (3*n) := by
    intro s _
    have f := C.lip (legal_site n s i j t e b) (legal_site n (s+1) i j t e b)
      (by positivity) (translate.mpr (site_step r s (by positivity : 0 ≤ 3*ε) q i j))
    exact fun m => ⟨(f m).1.trans (add_le_add le_rfl (stride l t d)),
      (f m).2.trans (add_le_add le_rfl (stride l t d))⟩
  have left (i j) : F i j 0 = F i 0 0 := by unfold F; rw [start r n _ i j]
  have right (i j) : F i j (3*n) = F 0 j (3*n) := by unfold F; rw [finish r _ i j q]
  obtain ⟨i,j,k,w,z,h,s,hs,o,ho,p⟩ :=
    crossing d.le (fun i => F i 0 0) (fun j => F 0 j (3*n)) F left right small
  by_contra! a
  have x := a (i,j,⟨s,by omega⟩)
  have y := a (k,w,⟨o,by omega⟩)
  have g := translate.mp (Packing.pair x y (Subsingleton.elim _ _) p)
  exact separated (s:=s) (t:=o) v (by positivity : 0 < 3*ε) q z h (by
    rw [show 3*ε/3 = ε by ring]
    exact g)

end
end Channel.Planar
