import Channel.ModPositive
import Channel.Pixel
import Channel.SliceCode

/-! A single finite uniform test at positive noise for a scalar
modulus. Its spacing uses the modulus and the tolerances only. -/
namespace Channel.Modulus
open MeasureTheory Presentation.Mesh Query
open scoped Classical
noncomputable section

variable {m r n M : ℕ} {ω : ℝ → ℝ} {a ε δ p : ℝ} {C : Code r M ω}

def Fine (ω : ℝ → ℝ) (ε δ : ℝ) (n : ℕ) :=
  1/((n+1:ℕ):ℝ) ≤ ε ∧ ω (1/(n+1:ℕ)) ≤ δ/2

theorem fine_exists (s : Shape ω) (u : 0 < ε) (d : 0 < δ) :
    ∃ n, Fine ω ε δ n := by
  obtain ⟨t,pt,vt,w⟩ := s.small (half_pos d)
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (lt_min u pt)
  have e : 1/((n+1:ℕ):ℝ) ≤ min ε t := by simpa using h.le
  obtain ⟨v,a⟩ := le_min_iff.mp e
  exact ⟨n,v,(s.mono ⟨by positivity,a.trans vt⟩ ⟨pt.le,vt⟩ a).trans w⟩

def expand (C : Code r M ω) (n : ℕ) : Code r M ω where
  analog := C.analog
  digital x := C.digital (pixel n x)
  decode i z := clip (C.decode i z)
  bounded := C.bounded
  control := C.control
  tag := C.tag.comp (pixel_borel n r)
  table := clip_meas.comp C.table

theorem grid_to_uniform (s : Shape ω) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (a : Fine ω ε δ n) (w : Pass C (grid n r) ε δ p) :
    Pass (expand C n) (uniform r) (min 1 (2*ε)) (δ/2) p := by
  obtain ⟨E,e,z,g⟩ := w
  refine ⟨(tiled n Eᶜ)ᶜ,(tiled_borel _ _).compl,(tiled_failure n e).trans_le z,?_⟩
  intro x hx b y hy
  obtain ⟨q,j,t⟩ := tiled_close (Set.notMem_compl_iff.mp b)
  have near : dist x (pixel n x) ≤ ε := t.trans a.1
  have move : dist (C.analog x) (C.analog (pixel n x)) ≤ δ/2 := by
    have low := s.lower _ (show dist x (pixel n x) ∈ Set.Icc (0:ℝ) 1 from
      ⟨dist_nonneg,near.trans v⟩)
    exact ((within_dist (dist_nonneg.trans low)).mp (C.control hx q)).trans
      ((s.mono ⟨dist_nonneg,near.trans v⟩ ⟨by positivity,a.1.trans v⟩ t).trans a.2)
  have h : dist (C.analog x) y ≤ δ/2 := (within_dist (half_pos d).le).mp hy
  have c := g _ q j y ((within_dist d.le).mpr
    ((dist_triangle _ (C.analog x) _).trans (by linarith [dist_comm (C.analog (pixel n x)) (C.analog x)])))
  apply (within_dist (le_min zero_le_one (by positivity))).mpr
  apply le_trans (clip_near hx _)
  apply min_le_min le_rfl
  rw [two_mul]
  exact (dist_triangle _ (pixel n x) _).trans (add_le_add near ((within_dist u.le).mp c))

def Grid (r : ℕ) (ω : ℝ → ℝ) (n : ℕ) (ε δ p : ℝ) (M : ℕ) :=
  ∃ A : Code r M ω, Pass A (grid n r) ε δ p

end
end Channel.Modulus
