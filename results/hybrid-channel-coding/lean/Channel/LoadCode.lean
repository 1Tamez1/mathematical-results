import Channel.CongestionLower
import Presentation.SlotUniversal

/-! A recovery guarantee on the skeleton bounds the number of incident
closed faces. The output alphabet is used only in the proof of that count. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n h k r M : ℕ} {R : ℝ} {a b : Box n r} {z : Vec r}

def nearby (n : ℕ) (z : Vec r) :=
  univ.filter (fun a : Box n r => ∃ x ∈ face a, dist x z ≤ 1)

def faceTag (a : Box n r) : Fin r → Fin 4 × Fin 2 :=
  fun i => (⟨low (axis a i) % 4,Nat.mod_lt _ (by decide)⟩,
    ⟨(line n).dim (axis a i),Nat.lt_succ_of_le (line_depth n _)⟩)

lemma around_corner (p : a ∈ nearby n z) (i : Fin r) :
    (low (axis a i) : ℝ) ≤ z i + 1 ∧ z i ≤ (low (axis a i) : ℝ) + 2 := by
  obtain ⟨x,u,v⟩ := (mem_filter.mp p).2
  obtain ⟨l,g⟩ := (within_dist zero_le_one).mpr v i
  have t : x i ≤ (low (axis a i) : ℝ) + 1 :=
    (in_face.mp u i).2.trans (by exact_mod_cast short (axis a i))
  exact ⟨(in_face.mp u i).1.trans l,by linarith⟩

lemma shape_eq {c d : PathCell n} (u : low c = low d)
    (v : (line n).dim c = (line n).dim d) : c = d := by
  rcases c with c|c <;> rcases d with d|d
  · exact congrArg Sum.inl (Fin.ext u)
  · contradiction
  · contradiction
  exact congrArg Sum.inr (Fin.ext u)

lemma tight_inj (u : a ∈ nearby n z) (v : b ∈ nearby n z) (e : faceTag a = faceTag b) :
    a = b := by
  apply axis_ext
  intro i
  have w := congrFun e i
  have c : low (axis a i) % 4 = low (axis b i) % 4 :=
    congrArg (fun p => p.1.val) w
  have g : (line n).dim (axis a i) = (line n).dim (axis b i) :=
    congrArg (fun p => p.2.val) w
  obtain ⟨x,y⟩ := around_corner u i
  obtain ⟨x',y'⟩ := around_corner v i
  apply shape_eq _ g
  apply mod_close c
  · exact_mod_cast (show (low (axis a i) : ℝ) < low (axis b i) + 4 by linarith)
  exact_mod_cast (show (low (axis b i) : ℝ) < low (axis a i) + 4 by linarith)

lemma nearby_count (n : ℕ) (z : Vec r) : (nearby n z).card ≤ 8^r := by
  have p := card_le_card_of_injOn (s:=nearby n z) (t:=univ) faceTag
    (fun _ _ => mem_univ _) (fun _ ha _ hb => tight_inj ha hb)
  simpa using p

lemma normalize_close {x y : Vec r} {a : ℝ} (pR : 0 < R) (u : Within a x y) :
    Within (a/R) (normalize R x) (normalize R y) := by
  intro i
  simp only [normalize,← add_div]
  exact ⟨div_le_div_of_nonneg_right (u i).1 pR.le,div_le_div_of_nonneg_right (u i).2 pR.le⟩

lemma cancel_stretch (pR : 0 < R) (x : Vec k) :
    normalize R (stretch R x) = x := funext fun _ => mul_div_cancel_right₀ _ pR.ne'

def geometric (n : ℕ) (R : ℝ) (C : RealCode r k M 1) (x : Vec r) :=
  stretch R (C.analog (normalize n x))

lemma geo_lip (pn : 0 < n) (pR : 0 < R) (C : RealCode r k M 1) :
    LipschitzOnWith ⟨R/n,by positivity⟩ (geometric n R C) (side n r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x vx y vy
  have npos : (0:ℝ) < n := by positivity
  have a := normalize_close npos ((within_dist dist_nonneg).mpr (le_refl (dist x y)))
  have b := C.lip (normalized npos vx) (normalized npos vy) (by positivity) a
  exact ((within_dist (by positivity)).mp (stretch_near pR b)).trans_eq (by
    change 1 * (dist x y / n) * R = R / n * dist x y
    ring)

lemma geo_range (pn : 0 < n) (pR : 0 < R) (C : RealCode r k M 1) :
    Set.MapsTo (geometric n R C) (side n r) (side R k) := by
  intro x vx
  have b := C.bounded (normalized (by positivity) vx)
  exact ⟨fun i => mul_nonneg (b i).1 pR.le,
    fun i => mul_le_of_le_one_left pR.le (b i).2⟩

def Safe (n h : ℕ) (R : ℝ) (C : RealCode r k M 1) : Prop :=
  ∀ x ∈ skeleton n r h, C.Good (1/(n:ℝ)) (1/R) (normalize n x)

theorem geo_load (pn : 0 < n) (pR : 0 < R) {C : RealCode r k M 1}
    (good : Safe n h R C) : Load n h (geometric n R C) (M * 8^r) := by
  intro y
  let centers := fun i => stretch n (C.decode i (normalize R y))
  have sub : touched n h (geometric n R C) y ⊆
      univ.biUnion (fun i => nearby n (centers i)) := by
    intro a ha
    obtain ⟨d,x,v,g⟩ := (mem_filter.mp ha).2
    have q := normalize_close pR ((within_dist zero_le_one).mpr g)
    rw [geometric,cancel_stretch pR] at q
    have u := good x ⟨a,d,v⟩ _ q
    have pos : 0 < (n:ℝ) := by positivity
    have b := stretch_near pos u
    rw [norm_stretched _ _ pos,div_mul_cancel₀ _ pos.ne'] at b
    exact mem_biUnion.mpr ⟨C.digital (normalize n x),mem_univ _,
      mem_filter.mpr ⟨mem_univ _,x,v,(within_dist zero_le_one).mp b⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  exact (sum_le_sum (s:=univ) (fun i _ => nearby_count n (centers i))).trans_eq (by simp)

end
end Channel.Skeleton

