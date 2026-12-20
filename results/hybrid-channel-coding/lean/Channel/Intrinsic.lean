import Channel.TheoremEight
import Channel.Blocked

/-! Intrinsic dimension of a query. A fixed side fiber can contain no
recoverable cube of dimension higher than a common coordinate chart,
even with finitely many labels and nonlinear coordinate maps. This uses
just the exact digital covering and packing bounds. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {d s m r t B : ℕ} {P : Problem d s m} {C J : ℝ}

/-- Covering the feature cube on a chart also covers any recoverable
cube on a fixed side fiber. This inequality includes label costs. -/
lemma digital_comparison (A : Chart P r B C) (V : Slice P t J) (c : 0 < C) (j : 0 < J)
    (n : ℕ) (u : 0 < n) :
    n^t ≤ B * (⌈J*C⌉₊ * n)^r := by
  let ε := 1/(2*J*n)
  have e : 0 < ε := by unfold ε; positivity
  have b : J*ε ≤ 1 := by
    have q : (1:ℝ) ≤ n := by exact_mod_cast u
    rw [show J*ε = 1/(2*n:ℝ) by dsimp [ε]; field_simp]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have w := Digital.all_upper r 0 0 zero_le_one (div_pos e c)
  have a := V.all zero_le_one j.le e.le (A.all zero_le_one c e.le w)
  rw [min_eq_right b] at a
  have y : Mall t 0 1 (J*ε) 0 ≤ B * Digital.count r (ε/C) := min_le_code a
  rw [(exact_digital t 0 zero_le_one (mul_pos j e) le_rfl le_rfl zero_lt_one
    (Or.inl rfl)).1,show 1/(2*(J*ε)) = (n:ℝ) by dsimp [ε]; field_simp,
    Nat.ceil_natCast,Digital.count] at y
  refine y.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.ceil_le.mpr ?_) _))
  rw [Nat.cast_mul,show 1/(2*(ε/C)) = J*C*n by dsimp [ε]; field_simp]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem slice_le_chart (A : Chart P r B C) (V : Slice P t J) (c : 0 < C) (j : 0 < J) :
    t ≤ r := by
  let n := B * ⌈J*C⌉₊ ^ r + 1
  have pn : 0 < n := Nat.succ_pos _
  have g := digital_comparison A V c j n pn
  rw [mul_pow,← mul_assoc] at g
  by_contra! h
  have w := Nat.pow_le_pow_right pn (show r+1 ≤ t from h)
  rw [pow_succ,mul_comm (n^r)] at w
  exact (not_lt_of_ge (w.trans g)) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
    (pow_pos pn _))

def chartDims (P : Problem d s m) : Set ℕ :=
  {u | ∃ b c, 0 < c ∧ Nonempty (Chart P u b c)}

def sliceDims (P : Problem d s m) : Set ℕ :=
  {u | ∃ j, 0 < j ∧ Nonempty (Slice P u j)}

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- The linear-algebra rank is both the smallest possible feature dimension
with finitely many digital labels and the largest recoverable cube dimension. -/
theorem Pieces.intrinsic (D : Pieces P ι) :
    IsLeast (chartDims P) D.rank ∧ IsGreatest (sliceDims P) D.rank := by
  obtain ⟨C,c,⟨A⟩⟩ := D.chart
  obtain ⟨J,j,⟨V⟩⟩ := D.slice
  have h := zero_lt_one.trans_le c
  have u := zero_lt_one.trans_le j
  refine ⟨⟨⟨_,_,h,⟨A⟩⟩,?_⟩,⟨⟨_,u,⟨V⟩⟩,?_⟩⟩
  · rintro b ⟨a,y,p,⟨F⟩⟩
    exact slice_le_chart F V p u
  rintro b ⟨y,p,⟨F⟩⟩
  exact slice_le_chart A F h p

theorem Pieces.rank_unique (D : Pieces P ι) (D' : Pieces P κ) : D.rank = D'.rank :=
  D.intrinsic.1.unique D'.intrinsic.1

theorem Pieces.rank_zero_iff (D : Pieces P ι) :
    D.rank = 0 ↔ ∃ G : Vec s → Vec m, Measurable G ∧ ContinuousOn G (P.side '' P.domain) ∧
       ∀ x ∈ P.domain, G (P.side x) = P.value x := by
  refine ⟨D.side_only,?_⟩
  rintro ⟨G,b,_,e⟩
  let A : Chart P 0 1 1 := {
    feature := fun _ => 0
    index := fun _ => 0
    combine := fun _ y _ => G y
    mem := fun _ _ i => Fin.elim0 i
    nonexp := fun _ _ _ _ => by simp
    correct := fun x v _ => by rw [e x v,dist_self]; positivity
    feature_meas := measurable_const
    index_meas := measurable_const
    combine_meas := b.comp (measurable_fst.comp measurable_snd) }
  exact Nat.eq_zero_of_le_zero (D.intrinsic.1.2 (show 0 ∈ chartDims P from
    ⟨_,_,zero_lt_one,⟨A⟩⟩))

end
end Channel.Query
