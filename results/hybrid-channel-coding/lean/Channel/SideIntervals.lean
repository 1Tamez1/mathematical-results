import Channel.Problem

/-! In dimension one a union of arbitrary closed intervals of a
common positive length is Borel. Group them by an interior rational
point. This eliminates a free coordinate on a side of a square. -/
namespace Channel.Failure
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {δ : ℝ} {k : ℕ}

def segment (S : Set ℝ) (δ : ℝ) := {u : ℝ | ∃ t ∈ S, u ≤ t+δ ∧ t ≤ u+δ}

def gathered (S : Set ℝ) (δ q : ℝ) :=
  {u : ℝ | ∃ t ∈ S, q ≤ t+δ ∧ t ≤ q+δ ∧ u ≤ t+δ ∧ t ≤ u+δ}

lemma interval (S : Set ℝ) (δ q : ℝ) : OrdConnected (gathered S δ q) := by
  rw [ordConnected_def]
  rintro a ⟨x,hx,p,xq,_,xa⟩ b ⟨y,hy,r,yq,by',_⟩ u ⟨f,g⟩
  rcases le_total u q with l|l
  · exact ⟨x,hx,p,xq,l.trans p,xa.trans (add_le_add f le_rfl)⟩
  exact ⟨y,hy,r,yq,g.trans by',yq.trans (add_le_add l le_rfl)⟩

lemma segment_borel (S : Set ℝ) (d : 0 < δ) : MeasurableSet (segment S δ) := by
  have E : segment S δ = ⋃ q : ℚ, gathered S δ q := by
    ext x
    constructor
    · rintro ⟨t,h,a,b⟩
      obtain ⟨q,f,g⟩ := exists_rat_btwn (show t-δ < t+δ by linarith)
      exact mem_iUnion.mpr ⟨q,t,h,g.le,by linarith,a,b⟩
    intro w
    obtain ⟨q,t,h,_,_,a,b⟩ := mem_iUnion.mp w
    exact ⟨t,h,a,b⟩
  rw [E]
  exact MeasurableSet.iUnion fun _ => (interval S _ _).measurableSet

def expanded (S : Set (Vec k)) (δ : ℝ) := {x | ∃ y ∈ S, Within δ x y}

def tip (δ : ℝ) (s : Fin k → Bool) (x : Vec k) : Vec k :=
  fun i => if s i then x i + δ else x i - δ

lemma tip_meas (δ : ℝ) (s : Fin k → Bool) : Measurable (tip δ s) := by
  apply measurable_pi_lambda
  intro i
  simp only [tip]
  split <;> fun_prop

lemma tip_close (z : 0 ≤ δ) (s : Fin k → Bool) (x : Vec k) :
    Within δ x (tip δ s x) := by
  intro i
  unfold tip
  split <;> constructor <;> linarith

lemma tip_or_interior {x y : Vec k} (a : Within δ x y) :
    (∃ s, tip δ s x = y) ∨ ∃ i, x i-δ < y i ∧ y i < x i+δ := by
  by_cases t : ∃ i, x i-δ < y i ∧ y i < x i+δ
  · exact Or.inr t
  left
  refine ⟨fun i => decide (y i = x i + δ),funext fun i => ?_⟩
  by_cases b : y i = x i + δ
  · simp [tip,b]
  have v := lt_of_le_of_ne (a i).2 b
  have w : ¬ x i-δ < y i := fun h => t ⟨i,h,v⟩
  simp only [tip,decide_eq_true_eq,if_neg b]
  linarith [(a i).1]

def other (i j : Fin k) := ∀ l, l = i ∨ l = j

lemma partner (h : k ≤ 2) (i : Fin k) : ∃ j, other i j := by
  by_cases e : ∃ j, j ≠ i
  · obtain ⟨j,t⟩ := e
    exact ⟨j,fun l => by omega⟩
  exact ⟨i,fun l => Or.inl (by_contra fun t => e ⟨l,t⟩)⟩

def shadow (S : Set (Vec k)) (i j : Fin k) (p q : ℚ) : Set ℝ :=
  (fun y => y j) '' {y : Vec k | y ∈ S ∧ (p:ℝ) < y i ∧ y i < (q:ℝ)}

def side (S : Set (Vec k)) (δ : ℝ) (i j : Fin k) (p q : ℚ) : Set (Vec k) :=
  {x | x i - δ < (p:ℝ) ∧ (q:ℝ) < x i + δ ∧ x j ∈ segment (shadow S i j p q) δ}

lemma side_borel (S : Set (Vec k)) (d : 0 < δ) (i j : Fin k) (p q : ℚ) :
    MeasurableSet (side S δ i j p q) := by
  have g : Measurable (fun x : Vec k => x i) := measurable_pi_apply i
  have b : Measurable (fun x : Vec k => x j) := measurable_pi_apply j
  exact (measurableSet_lt (g.sub_const δ) (measurable_const (a:=(p:ℝ)))).inter
    ((measurableSet_lt (measurable_const (a:=(q:ℝ))) (g.add_const δ)).inter
      (b (segment_borel (shadow S i j p q) d)))

lemma side_subset (S : Set (Vec k)) (δ : ℝ) {i j : Fin k} (s : other i j)
    (p q : ℚ) : side S δ i j p q ⊆ expanded S δ := by
  rintro x ⟨a,b,t,⟨y,⟨e,g,h⟩,rfl⟩,l,u⟩
  refine ⟨y,e,fun v => ?_⟩
  rcases s v with rfl|rfl
  · exact ⟨by linarith,by linarith⟩
  exact ⟨l,u⟩

theorem expanded_borel (h : k ≤ 2) {S : Set (Vec k)} (s : MeasurableSet S)
    (d : 0 < δ) : MeasurableSet (expanded S δ) := by
  have E : expanded S δ = (⋃ t, tip δ t ⁻¹' S) ∪
      ⋃ i, ⋃ j, ⋃ (_ : other i j), ⋃ p, ⋃ q, side S δ i j p q := by
    ext x
    constructor
    · rintro ⟨y,e,w⟩
      rcases tip_or_interior w with ⟨t,rfl⟩|⟨i,u,v⟩
      · exact Or.inl (mem_iUnion.mpr ⟨t,e⟩)
      obtain ⟨j,f⟩ := partner h i
      obtain ⟨p,g,l⟩ := exists_rat_btwn u
      obtain ⟨q,b,m⟩ := exists_rat_btwn v
      right
      simp only [mem_iUnion]
      exact ⟨i,j,f,p,q,g,m,y j,⟨y,⟨e,l,b⟩,rfl⟩,w j⟩
    rintro (a|a)
    · obtain ⟨t,b⟩ := mem_iUnion.mp a
      exact ⟨_,b,tip_close d.le _ _⟩
    simp only [mem_iUnion] at a
    obtain ⟨i,j,f,p,q,g⟩ := a
    exact side_subset _ _ f _ _ g
  rw [E]
  exact (MeasurableSet.iUnion fun t => tip_meas δ t s).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun p =>
        MeasurableSet.iUnion fun q => side_borel _ d i j p q)

end
end Channel.Failure
