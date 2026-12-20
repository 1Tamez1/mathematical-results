import Channel.ModCone

/-! The signal is prescribed on an arbitrary subset of the cube. Adding
zero to the lower cone values handles an empty set of prescribed sites. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {r : ℕ} {ω : ℝ → ℝ} {S : Set (Vec r)} {f : Vec r → ℝ}

def cones (ω : ℝ → ℝ) (S : Set (Vec r)) (f : Vec r → ℝ) (x : Vec r) :=
  insert (0:ℝ) ((fun y => f y - ω (dist y x)) '' S)

def extend (ω : ℝ → ℝ) (S : Set (Vec r)) (f : Vec r → ℝ) (x : Vec r) : Vec 1 :=
  fun _ => sSup (cones ω S f x)

structure Fits (ω : ℝ → ℝ) (S : Set (Vec r)) (f : Vec r → ℝ) : Prop where
  domain : ∀ x ∈ S, Cube x
  bounds : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1
  smooth : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y + ω (dist x y)

lemma upper {x : Vec r} {a : ℝ} (z : 0 ≤ a)
    (b : ∀ y ∈ S, f y - ω (dist y x) ≤ a) : a ∈ upperBounds (cones ω S f x) := by
  rintro _ (rfl | ⟨y,h,rfl⟩)
  · exact z
  exact b _ h

lemma cone_exists (ω : ℝ → ℝ) (S : Set (Vec r)) (f : Vec r → ℝ) (x : Vec r) :
    (cones ω S f x).Nonempty := ⟨0,Set.mem_insert _ _⟩

lemma Fits.cap (h : Fits ω S f) (s : Shape ω) {x : Vec r} (b : Cube x) :
    1 ∈ upperBounds (cones ω S f x) :=
  upper zero_le_one fun y v => (sub_le_self _ (s.nonneg (h.domain y v) b)).trans (h.bounds y v).2

lemma Fits.limit (h : Fits ω S f) (s : Shape ω) {x : Vec r} (b : Cube x) :
    Cube (extend ω S f x) :=
  fun _ => ⟨le_csSup ⟨1,h.cap s b⟩ (Set.mem_insert _ _),
    csSup_le (cone_exists _ _ _ _) (h.cap s b)⟩

lemma Fits.above (h : Fits ω S f) (s : Shape ω) {x : Vec r} (b : Cube x)
    {y : Vec r} (u : y ∈ S) (i : Fin 1) :
    f y - ω (dist y x) ≤ extend ω S f x i :=
  le_csSup ⟨1,h.cap s b⟩ (Set.mem_insert_of_mem _ ⟨y,u,rfl⟩)

lemma Fits.agrees (h : Fits ω S f) (s : Shape ω) {x : Vec r} (u : x ∈ S) (i : Fin 1) :
    extend ω S f x i = f x := by
  refine le_antisymm (csSup_le (cone_exists _ _ _ _) (upper (h.bounds x u).1 ?_)) ?_
  · intro y v
    exact sub_le_iff_le_add.mpr (h.smooth y v x u)
  simpa only [dist_self,s.zero,sub_zero] using h.above s (h.domain x u) u i

lemma Fits.diff (h : Fits ω S f) (s : Shape ω) {x y : Vec r} (b : Cube x) (c : Cube y)
    (i : Fin 1) : extend ω S f x i ≤ extend ω S f y i + ω (dist x y) := by
  refine csSup_le (cone_exists _ _ _ _)
    (upper (add_nonneg (h.limit s c i).1 (s.nonneg b c)) ?_)
  intro z v
  linarith [s.triangle (h.domain z v) b c,h.above s c v i]

theorem Fits.control (h : Fits ω S f) (s : Shape ω) : Controlled ω (extend ω S f) := by
  intro x y b c i
  exact ⟨h.diff s b c i,by rw [dist_comm]; exact h.diff s c b i⟩

end
end Channel.Modulus.Seeded
