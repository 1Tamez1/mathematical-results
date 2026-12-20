import Channel.ModSmooth
import Channel.Pixel
import Channel.TestMinimum
import Channel.Rescale

/-! Regular grids at arbitrary resolution. A converse on the continuum
can be applied at a wider noise scale by supplementing the tag with the
residue of each signal bin. At most a dimension-dependent multiple of
(Δ/δ)^k such labels are needed. -/
namespace Channel.Regular
open MeasureTheory Presentation.Mesh Query
open scoped Classical
noncomputable section

variable {n r k M : ℕ} {L ε δ p a : ℝ} {C : RealCode r k M L}

def space (n : ℕ) : ℝ := 1/((n+1:ℕ):ℝ)
def tol (n : ℕ) (ε : ℝ) : ℝ := max ε (space n)
def noise (n : ℕ) (L δ : ℝ) : ℝ := max δ (min 1 (L*space n))
def rate (n r k : ℕ) (L ε δ p : ℝ) :=
  max 1 (riskPrice r k (1/tol n ε) L (noise n L δ) p * (δ/noise n L δ)^k)

def Trial (n r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ C : RealCode r k M L, Pass C (grid n r) ε δ p

lemma space_pos (n : ℕ) : 0 < space n := by unfold space; positivity

lemma space_le (n : ℕ) : space n ≤ 1 :=
  (div_le_one (by positivity)).mpr (by norm_cast; omega)

lemma tol_bounds (n : ℕ) (v : ε ≤ 1) : 0 < tol n ε ∧ tol n ε ≤ 1 :=
  ⟨(space_pos n).trans_le (le_max_right _ _),max_le v (space_le n)⟩

lemma noise_bounds (n : ℕ) (L : ℝ) (v : δ ≤ 1) :
    δ ≤ noise n L δ ∧ noise n L δ ≤ 1 :=
  ⟨le_max_left _ _,max_le v (min_le_left _ _)⟩

lemma noise_small (b : δ < noise n L δ) : noise n L δ ≤ L*space n := by
  unfold noise at *
  exact (le_max_iff.mp (le_refl _)).resolve_left b.not_ge |>.trans (min_le_right _ _)

lemma drift (C : RealCode r k M L) (δ : ℝ) {x y : Vec r}
    (v : Cube x) (w : Cube y) (t : dist x y ≤ space n) :
    Within (noise n L δ) (C.analog x) (C.analog y) := by
  intro i
  have g := C.lip v w (space_pos n).le ((within_dist (space_pos n).le).mpr t) i
  have h : min 1 (L*space n) ≤ noise n L δ := le_max_right _ _
  have f := C.bounded v i
  have q := C.bounded w i
  rcases min_choice (1:ℝ) (L*space n) with u|u <;>
    constructor <;> linarith [g.1,g.2,f.1,f.2,q.1,q.2]

abbrev colors (k : ℕ) (a δ : ℝ) := Fin k → Fin (Modulus.toll a δ)

def pack (M k : ℕ) (a δ : ℝ) :
    (Fin M × colors k a δ) ≃ Fin (M * Modulus.toll a δ ^ k) :=
  Fintype.equivFinOfCardEq (by simp [colors])

def label (C : RealCode r k M L) (a δ : ℝ) (x : Vec r) :=
  pack M k a δ (C.digital x, fun i => Modulus.residue a δ ⌊C.analog x i / δ⌋₊)

def coarseTable (C : RealCode r k M L) (a δ : ℝ)
    (j : Fin (M * Modulus.toll a δ ^ k)) (z : Fin k → ℤ) :=
  let v := (pack M k a δ).symm j
  clip (C.decode v.1 (fun i => (Modulus.restore a δ (v.2 i) (z i):ℝ)*δ))

def transfer (C : RealCode r k M L) (n : ℕ) (a δ : ℝ) :
    RealCode r k (M * Modulus.toll a δ ^ k) L where
  analog := C.analog
  bounded := C.bounded
  lip := C.lip
  digital x := label C a δ (pixel n x)
  decode j y := coarseTable C a δ j (reading a y)

lemma transfer_legal (C : RealCode r k M L) (n : ℕ) (a δ : ℝ) :
    Legal (transfer C n a δ) := by
  refine ⟨?_,table_borel a (coarseTable C a δ)⟩
  apply from_signature (coarse_borel (r:=r) (n+1))
  intro x y g
  have e : pixel n x = pixel n y := by
    funext j
    simp only [pixel]
    rw [show ⌊((n+1:ℕ):ℝ)*x j⌋₊ = ⌊((n+1:ℕ):ℝ)*y j⌋₊ from congrFun g j]
  exact congrArg (label C a δ) e

lemma relay (C : RealCode r k M L) (d : 0 < δ) (e : δ ≤ a)
    {x : Vec r} (v : Cube x) {y z : Vec k} (h : Within a y (C.analog x))
    (t : Within a y z) (u : C.Good ε δ x) :
    ∃ b : Vec r, Within ε x b ∧
      coarseTable C a δ (label C a δ x) (reading a z) = clip b := by
  let q (i : Fin k) := ⌊C.analog x i / δ⌋₊
  let w (i : Fin k) := (q i:ℝ)*δ
  have g (i) := Modulus.rounded d (C.bounded v i).1
  refine ⟨C.decode (C.digital x) w,u _ (fun i => ?_),?_⟩
  · exact ⟨(g i).2.le,(g i).1.trans (le_add_of_nonneg_right d.le)⟩
  have b (i : Fin k) :
      Modulus.restore a δ (Modulus.residue a δ (q i)) (reading a z i) = q i := by
    apply Modulus.restore_eq d e
    obtain ⟨l,m⟩ := reading_range (d.trans_le e) z i
    refine ⟨rfl,?_,?_⟩ <;> unfold q <;>
      linarith [(g i).1,(g i).2,(h i).1,(h i).2,(t i).1,(t i).2]
  simp only [coarseTable,label,Equiv.symm_apply_apply]
  change clip (C.decode _ (fun i => (Modulus.restore a δ
    (Modulus.residue a δ (q i)) (reading a z i):ℝ)*δ)) = _
  simp only [b,w]

theorem grid_to_uniform (d : 0 < δ) (u : 0 < ε) (g : Pass C (grid n r) ε δ p) :
    Pass (transfer C n (noise n L δ) δ) (uniform r) (min 1 (2 * tol n ε))
      (noise n L δ) p := by
  obtain ⟨_,E,b,t,f⟩ := g
  refine ⟨transfer_legal _ _ _ _,(tiled n Eᶜ)ᶜ,(tiled_borel _ _).compl,
    (tiled_failure n b).trans_le t,?_⟩
  intro x hx a z hz
  obtain ⟨v,q,s⟩ := tiled_close (Set.notMem_compl_iff.mp a)
  obtain ⟨w,near,h⟩ := relay C (a:=noise n L δ) d (le_max_left _ _) v (drift C δ hx v s) hz
    (f _ v q)
  have i : 0 < tol n ε := u.trans_le (le_max_left _ _)
  apply (within_dist (le_min zero_le_one (by positivity))).mpr
  change dist x (coarseTable C _ _ (label C _ _ (pixel n x)) (reading _ z)) ≤ _
  rw [h]
  refine (clip_near hx w).trans (min_le_min le_rfl ?_)
  rw [two_mul]
  exact (dist_triangle _ (pixel n x) _).trans (add_le_add
    (s.trans (le_max_right _ _)) (((within_dist u.le).mp near).trans (le_max_left _ _)))

end
end Channel.Regular
