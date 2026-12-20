import Channel.SquareMedian
import Channel.ScalarGrid
import Channel.OneLess

/-! Rounding a decoder center to the nearest grid coordinate. If an
interval has sites more than 2ε apart, the rounded center of any
ε-ball meeting a segment is between the two endpoint indices. -/
namespace Channel.Square
open Finset MeasureTheory Presentation.Mesh Channel.Scalar
open scoped Classical
noncomputable section

variable {q r n M : ℕ} {u : Vec r} {ε L : ℝ} {a : Fin q → ℝ} {i j : Fin q}
    {x y : ℝ}

def Wide (a : Fin q → ℝ) (ε : ℝ) := ∀ i j, i < j → a i + 2*ε < a j

lemma Wide.monotone (h : Wide a ε) (e : 0 ≤ ε) : Monotone a := by
  intro i j w
  rcases w.eq_or_lt with g|g
  · rw [g]
  linarith [h i j g]

lemma nearest_between (h : Wide a ε) (e : 0 ≤ ε) (k : Fin q)
    (b : ∀ l, |y-a k| ≤ |y-a l|) (v : a i ≤ y+ε) (w : y ≤ a j+ε) :
    i ≤ k ∧ k ≤ j := by
  constructor
  · by_contra! p
    have d := h _ _ p
    have z := (le_abs_self _).trans (b i)
    rcases le_total (a i) y with c|c
    · rw [abs_of_nonneg (sub_nonneg.mpr c)] at z
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr c)] at z
    linarith
  by_contra! p
  have d := h _ _ p
  have z := (neg_le_abs _).trans (b j)
  rcases le_total (a j) y with c|c
  · rw [abs_of_nonneg (sub_nonneg.mpr c)] at z
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr c)] at z
  linarith

lemma round_segment (h : Wide a ε) (e : 0 ≤ ε) (k : Fin q)
    (b : ∀ l, |y-a k| ≤ |y-a l|) (v : x ≤ y+ε ∧ y ≤ x+ε)
    (w : min (a i) (a j) ≤ x ∧ x ≤ max (a i) (a j)) : Seg i j k := by
  rcases le_total i j with g|g
  · rw [min_eq_left (h.monotone e g),max_eq_right (h.monotone e g)] at w
    exact Or.inl (nearest_between h e k b (w.1.trans v.1)
      (v.2.trans (add_le_add w.2 le_rfl)))
  rw [min_eq_right (h.monotone e g),max_eq_left (h.monotone e g)] at w
  exact Or.inr (nearest_between h e k b (w.1.trans v.1)
    (v.2.trans (add_le_add w.2 le_rfl)))

lemma convex_between (a b : ℝ) {t : ℝ} (v : t ∈ Set.Icc (0:ℝ) 1) :
    min a b ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ max a b := by
  have p := v.1
  have q := sub_nonneg.mpr v.2
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (min_le_left a b) q,
    mul_le_mul_of_nonneg_left (min_le_right a b) p],
    by linarith [mul_le_mul_of_nonneg_left (le_max_left a b) q,
    mul_le_mul_of_nonneg_left (le_max_right a b) p]⟩

structure ArrayGrid (r n q : ℕ) (u : Vec r) (ε : ℝ) where
  rows : Fin r
  cols : Fin r
  site : Site q → Grid r (n+1)
  rowAt : Fin q → ℝ
  colAt : Fin q → ℝ
  rowWide : Wide rowAt ε
  colWide : Wide colAt ε
  rowVal : ∀ x, vertex u (site x) rows = rowAt x.1
  colVal : ∀ x, vertex u (site x) cols = colAt x.2

variable {G : ArrayGrid r n q u ε} {C : RealCode r 1 M L}

def ArrayGrid.rounds (G : ArrayGrid r n q u ε) (a : Site q) (y : Vec r) :=
  (∀ i, |y G.rows - G.rowAt a.1| ≤ |y G.rows - G.rowAt i|) ∧
  ∀ i, |y G.cols - G.colAt a.2| ≤ |y G.cols - G.colAt i|

lemma ArrayGrid.nearest (G : ArrayGrid r n q u ε) (p : 0 < q) (y : Vec r) :
    ∃ a : Site q, G.rounds a y := by
  haveI : NeZero q := ⟨p.ne'⟩
  obtain ⟨i,_,h⟩ := univ.exists_min_image (fun z => |y G.rows - G.rowAt z|) univ_nonempty
  obtain ⟨j,_,g⟩ := univ.exists_min_image (fun z => |y G.cols - G.colAt z|) univ_nonempty
  exact ⟨(i,j),fun _ => h _ (mem_univ _),fun _ => g _ (mem_univ _)⟩

lemma ArrayGrid.crossing {a b d : Site q} {y : Vec r} {t : ℝ} (e : 0 ≤ ε)
    (h : G.rounds d y) (p : t ∈ Set.Icc (0:ℝ) 1)
    (v : Within ε (chord u (G.site a) (G.site b) t) y) :
    Seg a.1 b.1 d.1 ∧ Seg a.2 b.2 d.2 := by
  constructor
  · apply round_segment G.rowWide e _ h.1 (v G.rows)
    rw [chord_eval,G.rowVal,G.rowVal]
    exact convex_between _ _ p
  apply round_segment G.colWide e _ h.2 (v G.cols)
  rw [chord_eval,G.colVal,G.colVal]
  exact convex_between _ _ p

lemma ArrayGrid.vertex_eq {a d : Site q} {y : Vec r} (e : 0 ≤ ε)
    (h : G.rounds d y) (p : Within ε (vertex u (G.site a)) y) : d = a := by
  have t := ArrayGrid.crossing (a:=a) (b:=a) e h
    (Set.left_mem_Icc.mpr zero_le_one) (by rwa [chord_zero])
  exact Prod.ext t.1.same t.2.same

end
end Channel.Square
