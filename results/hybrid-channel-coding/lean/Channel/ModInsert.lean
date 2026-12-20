import Channel.ModPattern

/-! Digit insertion for the scalar modulus test. A lower bound on
the change allowed between distinct grid sites replaces linear speed. -/
namespace Channel.Modulus.Mesh
open Presentation.Mesh MeasureTheory Finset Regular
open scoped Classical
noncomputable section

variable {n r M B D : ℕ} {a ε δ p : ℝ} {ω : ℝ → ℝ} {C : Code r M ω}

def burst (n : ℕ) (ω : ℝ → ℝ) (δ : ℝ) := max δ (min 1 (ω (space n)))

lemma burst_bounds (n : ℕ) (ω : ℝ → ℝ) (v : δ ≤ 1) :
    δ ≤ burst n ω δ ∧ burst n ω δ ≤ 1 :=
  ⟨le_max_left _ _,max_le v (min_le_left _ _)⟩

lemma base (n : ℕ) (ω : ℝ → ℝ) (d : 0 < δ) :
    ∃ B : ℕ, 0 < B ∧ burst n ω δ ≤ 32*δ*B ∧
      (B = 1 ∨ 16*δ*B ≤ burst n ω δ ∧ burst n ω δ ≤ ω (space n)) := by
  have t := (space_pos n).ne'
  simpa only [noise,div_mul_cancel₀ _ t,burst] using radix n (ω (space n)/space n) d

theorem insert (s : Shape ω) (C : Code r M ω)
    (d : 0 < δ) (e : δ ≤ a) (u : a ≤ 1) (tag : Point n r → Fin 1 → Fin B)
    (cost : B = 1 ∨ 16*δ*B ≤ a ∧ a ≤ ω (space n)) :
    ∃ f : Point n r → Vec 1, (∀ i, Cube (f i)) ∧
      (∀ i j, Within (ω (dist (sample i) (sample j))) (f i) (f j)) ∧
      ∀ i j, Within (δ+δ) (f i) (f j) → tag i = tag j ∧
        ∃ z, Within a (C.analog (sample i)) z ∧ Within a (C.analog (sample j)) z := by
  rcases cost with eq|⟨b,w⟩
  · subst B
    refine ⟨C.analog ∘ sample,fun i => C.bounded (sample_cube i),
      fun i j => C.control (sample_cube i) (sample_cube j),?_⟩
    intro i j h
    obtain ⟨z,p,q⟩ := Sample.common h
    refine ⟨Subsingleton.elim _ _,z,?_,?_⟩
    · change Within δ (C.analog (sample i)) z at p
      intro i
      constructor <;> linarith [(p i).1,(p i).2]
    change Within δ (C.analog (sample j)) z at q
    intro i
    constructor <;> linarith [(q i).1,(q i).2]
  let f (i : Point n r) (l : Fin 1) := level δ (C.analog (sample i) l) (tag i l)
  have est (i) (l) := level_estimate d b u (C.bounded (sample_cube i) l) (tag i l)
  refine ⟨f,fun i l => (est i l).1,?_,?_⟩
  · intro i j
    rcases lt_or_ge (dist (sample i) (sample j)) (space n) with t|t
    · have h := spacing (member i) (member j)
        ((within_dist dist_nonneg).mpr (le_refl (dist (sample i) (sample j)))) t
      rw [sample_inj h]
      exact Within.self _ (s.nonneg (sample_cube _) (sample_cube _))
    have h := w.trans (s.mono ⟨(space_pos n).le,space_le n⟩
      ⟨dist_nonneg,cube_dist (sample_cube i) (sample_cube j)⟩ t)
    intro l
    have q := C.control (sample_cube i) (sample_cube j) l
    have x := (est i l).2
    have y := (est j l).2
    unfold f
    constructor <;> linarith [x.1,x.2,y.1,y.2,q.1,q.2]
  intro i j g
  have h (l) := levels_unique d (g l).1 (g l).2
  refine ⟨funext (fun l => (h l).2),C.analog (sample i),Within.self _ (d.le.trans e),?_⟩
  intro l
  have x := (est i l).2
  have y := (est j l).2
  constructor <;> linarith [(h l).1,x.1,x.2,y.1,y.2]

theorem compress (s : Shape ω) (u : 0 ≤ ε) (d : 0 < δ)
    (e : δ ≤ a) (v : a ≤ 1) (g : Grid r ω n (tol n ε/3) a p M)
    (cost : B = 1 ∨ 16*δ*B ≤ a ∧ a ≤ ω (space n)) (size : M ≤ D*B^1) :
    Grid r ω n ε δ p D := by
  obtain ⟨C,c⟩ := g
  obtain ⟨U,b,h⟩ := allow c
  let A := splitTag 1 size
  let m (i : Point n r) := (A (C.digital (sample i))).1
  let tag (i : Point n r) := (A (C.digital (sample i))).2
  obtain ⟨F,y,w,f⟩ := insert s C d e v tag cost
  refine realize (tag:=m) (E:=U) (f:=F) s d.le ⟨b,y,w,?_⟩
  intro i hi j hj t q
  obtain ⟨g,z,ix,iy⟩ := f i j q
  have eq : C.digital (sample i) = C.digital (sample j) := A.injective (Prod.ext t g)
  have hh := h i hi z ix
  rw [eq] at hh
  have k := precise (member _) (member _) u hh (h j hj z iy)
  intro l
  constructor <;> linarith [(k l).1,(k l).2]

end
end Channel.Modulus.Mesh
