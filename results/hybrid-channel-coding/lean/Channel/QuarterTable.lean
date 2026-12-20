import Channel.QuarterWalls

/-! Three decoder boxes at each of the three outcomes of the scalar
comparison. The cell 110 is used at both strict outcomes. -/
namespace Channel.Quarter
open MeasureTheory Presentation.Mesh Finset Channel.ScalarPlan
open scoped Classical
noncomputable section

variable {t : ℝ} {x : Vec 3}

def tile (a b c : ℝ) : Vec 3 := ![a,b,c]

def red : Fin 3 → Vec 3 :=
  ![tile (1/4) (1/4) (1/4),tile (3/4) (1/4) (1/4),tile (3/4) (3/4) (1/4)]

def blue : Fin 3 → Vec 3 :=
  ![tile (1/4) (3/4) (3/4),tile (3/4) (3/4) (3/4),tile (3/4) (3/4) (1/4)]

def gray : Fin 3 → Vec 3 :=
  ![tile (1/4) (1/4) (3/4),tile (3/4) (1/4) (3/4),tile (1/4) (3/4) (1/4)]

def read (i : Fin 3) (y : ℝ) :=
  if y < 1/2 then red i else if 1/2 < y then blue i else gray i

lemma read_borel (i : Fin 3) : Measurable (read i) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

def close (v w : ℝ) := v ≤ w+1/4 ∧ w ≤ v+1/4

lemma small {a : ℝ} (p : 0 ≤ a ∧ a ≤ 1) (g : a ≤ 1/2) : close a (1/4) := by
  constructor <;> linarith [p.1]

lemma large {a : ℝ} (p : 0 ≤ a ∧ a ≤ 1) (g : 1/2 ≤ a) : close a (3/4) := by
  constructor <;> linarith [p.2]

lemma tile_ok {a b c : ℝ} (g : close (x 0) a) (h : close (x 1) b) (w : close (x 2) c) :
    Within (1/4) x (tile a b c) := by
  intro i
  fin_cases i
  · exact g
  · exact h
  exact w

lemma red_hit (p : Cube x) (q : signal t x < 1/2) : ∃ i, Within (1/4) x (red i) := by
  obtain ⟨z,u,_⟩ := below.mp q
  have w := small (p 2) z.le
  rcases le_total (x 1) (1/2) with a|a
  · rcases le_total (x 0) (1/2) with b|b
    · exact ⟨0,tile_ok (small (p 0) b) (small (p 1) a) w⟩
    exact ⟨1,tile_ok (large (p 0) b) (small (p 1) a) w⟩
  exact ⟨2,tile_ok (large (p 0) (u.resolve_left a.not_gt).le) (large (p 1) a) w⟩

lemma blue_hit (p : Cube x) (q : 1/2 < signal t x) : ∃ i, Within (1/4) x (blue i) := by
  obtain ⟨y,u,_⟩ := above.mp q
  have w := large (p 1) y.le
  rcases le_total (1/2) (x 2) with a|a
  · rcases le_total (x 0) (1/2) with b|b
    · exact ⟨0,tile_ok (small (p 0) b) w (large (p 2) a)⟩
    exact ⟨1,tile_ok (large (p 0) b) w (large (p 2) a)⟩
  exact ⟨2,tile_ok (large (p 0) (u.resolve_left a.not_gt).le) w (small (p 2) a)⟩

lemma gray_hit (p : Cube x) (q : signal t x = 1/2) (w : Reg t x) :
    ∃ i, Within (1/4) x (gray i) := by
  rcases w.center q with ⟨u,v⟩|⟨b,u,v⟩
  · rcases le_total (x 0) (1/2) with b|b
    · exact ⟨0,tile_ok (small (p 0) b) (small (p 1) u) (large (p 2) v)⟩
    exact ⟨1,tile_ok (large (p 0) b) (small (p 1) u) (large (p 2) v)⟩
  exact ⟨2,tile_ok (small (p 0) b) (large (p 1) u) (small (p 2) v)⟩

lemma found (p : Cube x) (w : Reg t x) :
    ∃ i, Within (1/4) x (read i (signal t x)) := by
  rcases lt_trichotomy (signal t x) (1/2) with q|q|q
  · simpa only [read,if_pos q] using red_hit p q
  · simpa only [read,if_neg q.not_lt,if_neg q.not_gt] using gray_hit p q w
  simpa only [read,if_neg q.not_gt,if_pos q] using blue_hit p q

end
end Channel.Quarter
