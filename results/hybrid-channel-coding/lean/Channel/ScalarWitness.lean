import Channel.ScalarProfile

/-! Rounding all decoder centers at one cut gives a simultaneous
hitting table. At occupied vertex readings just the good vertices
can be used, even if the remaining fiber is exceptional. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

def site (b : ℕ) (v : Node r n) : Grid r (n*b+1) :=
  fun i => ⟨(v i).val*b,Nat.lt_succ_of_le (Nat.mul_le_mul_right b
    (Nat.lt_succ_iff.mp (v i).isLt))⟩

def row (u : Vec r) (n b : ℕ) (j : Fin r) (t : Fin (n+1)) :=
  u j + ((t.val*b:ℕ):ℝ)/(n*b+1:ℕ)

def nearest (u : Vec r) (b : ℕ) (v : Node r n) (y : Vec r) :=
  ∀ j i, |y j - row u n b j (v j)| ≤ |y j - row u n b j i|

lemma closest (u : Vec r) (n b : ℕ) (y : Vec r) :
    ∃ v : Node r n, nearest u b v y := by
  choose v h g using fun j => univ.exists_min_image (fun i => |y j-row u n b j i|) univ_nonempty
  exact ⟨v,fun j i => g j _ (mem_univ i)⟩

lemma between_rounded {a c v : Node r n} {u y : Vec r} {s : ℝ} {b : ℕ}
    (l : 0 ≤ ε) (q : 2*ε < (b:ℝ)/(n*b+1:ℕ)) (w : nearest u b v y)
    (h : s ∈ Set.Icc (0:ℝ) 1) (g : Within ε (chord u (site b a) (site b c) s) y) :
    Between a c v := by
  intro i
  apply Square.round_segment (Square.spacing (u i) q) l _ (w i) (g i)
  rw [chord_eval]
  exact Square.convex_between _ _ h

def samples (C : RealCode r 1 M L) (u : Vec r) (b : ℕ) (a : Node r n) :=
  value C (vertex u (site b a))

lemma tie_table (C : RealCode r 1 M L) (l : 0 ≤ ε) {b : ℕ}
    (q : 2*ε < (b:ℝ)/(n*b+1:ℕ)) {u : Vec r}
    (g : ∀ a : Node r n, C.Good ε 0 (vertex u (site b a))) (s : ℝ) :
    ∃ D : Fin M → Node r n, ∀ a : Node r n, samples C u b a = s → ∃ j, D j = a := by
  choose D h using fun i => closest u n b (Square.answer C s i)
  refine ⟨D,fun a e => ⟨C.digital (vertex u (site b a)),?_⟩⟩
  have t := Square.center (g a) e
  exact (between_rounded (a:=a) (c:=a) l q (h _) (Set.left_mem_Icc.mpr zero_le_one)
    (by rwa [chord_zero])).same

lemma hit_table (C : RealCode r 1 M L) (e : 0 ≤ ε) (l : 0 ≤ L) {b : ℕ}
    (q : 2*ε < (b:ℝ)/(n*b+1:ℕ)) {u : Vec r} (v : u ∈ little (n*b) r)
    {E : Set (Vec r)} (g : ∀ x ∈ little 0 r, x ∉ E → C.Good ε 0 x) {t : ℝ}
    (w : ∀ i j : Grid r (n*b+1), t ∉ badLevels C E u i j) :
    ∃ D : Fin M → Node r n, ∀ a c : Node r n, samples C u b a ≤ t → t ≤ samples C u b c →
      ∃ j, Between a c (D j) := by
  choose D h using fun i => closest u n b (Square.answer C t i)
  refine ⟨D,fun a c p f => ?_⟩
  let A := value C ∘ chord u (site b a) (site b c)
  have z : t ∈ Set.Icc (A 0) (A 1) := by
    simp only [A,Function.comp_apply,chord_zero,chord_one,Set.mem_Icc]
    exact ⟨p,f⟩
  obtain ⟨s,j,k⟩ := intermediate_value_Icc zero_le_one
    (chord_lip C l v (site b a) (site b c)).continuousOn z
  have y := g _ (chord_in (a:=site b a) (b:=site b c) v j) (fun d => w _ _ ⟨s,⟨j,d⟩,k⟩)
  have H := Square.center y (show value C (chord u (site b a) (site b c) s) = t from k)
  exact ⟨_,between_rounded e q (h _) j H⟩

end
end Channel.ScalarPlan
