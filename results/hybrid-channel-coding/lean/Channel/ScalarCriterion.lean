import Channel.ScalarDecide
import Channel.ScalarRealize
import Channel.ExtractScalar
import Channel.Literal
import Channel.UniformGap

/-! Equality of the operational minima and the two finite optima at
zero noise outside the reciprocal rounding thresholds. One-sided
bounds remain valid at each threshold. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool}

theorem all_iff (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : Room n ε) :
    AllPoints r 1 L ε 0 M ↔ accepts true r n M = true :=
  ⟨fun z => accepts_iff.mpr (all_plan u.le (zero_le_one.trans l) a.1 z),
    fun z => (accepts_iff.mp z).all l u v a.2⟩

theorem volume_iff (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : Room n ε) :
    UniformBudget r 1 L ε 0 0 M ↔ accepts false r n M = true :=
  ⟨fun z => accepts_iff.mpr (volume_plan u.le (zero_le_one.trans l) a.1 z),
    fun z => ((accepts_iff.mp z).lottery l u v a.2).worst u.le le_rfl _ (uniform_prior r)⟩

theorem worst_iff (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : Room n ε) :
    Worst r 1 L ε 0 0 M ↔ accepts false r n M = true :=
  ⟨fun z => (volume_iff l u v a).mp (z _ (uniform_prior r)),
    fun z => ((accepts_iff.mp z).lottery l u v a.2).worst u.le le_rfl⟩

theorem lottery_iff (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : Room n ε) :
    Lottery r 1 L ε 0 0 M ↔ accepts false r n M = true :=
  ⟨fun z => (worst_iff l u v a).mp (z.worst u.le le_rfl),
    fun z => (accepts_iff.mp z).lottery l u v a.2⟩

theorem closed (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : Room n ε) :
    (Domain.Everywhere r 1 L ε 0 M ↔ accepts true r n M = true) ∧
    (FinitePublic r 1 L ε 0 0 M ↔ accepts true r n M = true) ∧
    (Domain.Budget (Domain.volumeLaw r) 1 L ε 0 0 M ↔ accepts false r n M = true) ∧
    (Domain.ForEveryLaw r 1 L ε 0 0 M ↔ accepts false r n M = true) ∧
    (Lottery r 1 L ε 0 0 M ↔ accepts false r n M = true) := by
  have q : Admissible L ε 0 0 := ⟨l,u,v,le_rfl,zero_le_one,le_rfl,by norm_num⟩
  have c := zero_le_one.trans l
  exact ⟨(Domain.everywhere_iff c u.le le_rfl).trans (all_iff l u v a),
    finite_public_zero.trans (all_iff l u v a),
    (Domain.volume_iff q).trans (volume_iff l u v a),
    (Domain.every_law_iff c u.le le_rfl).trans (worst_iff l u v a),lottery_iff l u v a⟩

lemma minimized {Q : ℕ → Prop} (h : ∀ M, Q M ↔ accepts exactly r n M = true) :
    minimum Q = optimum exactly r n := by
  have t := result exactly r n
  have s := (h _).mpr (accepts_iff.mpr t.1)
  exact le_antisymm (min_le_code s)
    (t.2.2.2 _ (accepts_iff.mp ((h _).mp (min_spec ⟨_,s⟩))))

theorem exact (r : ℕ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : Room n ε) :
    Mall r 1 L ε 0 = optimum true r n ∧
    Mpub r 1 L ε 0 0 = optimum true r n ∧
    Domain.Mvol r 1 L ε 0 0 = optimum false r n ∧
    Mp r 1 L ε 0 0 = optimum false r n ∧
    Mlot r 1 L ε 0 0 = optimum false r n :=
  ⟨minimized (fun _ => all_iff l u v a),
    minimized (fun _ => finite_public_zero.trans (all_iff l u v a)),
    minimized (fun _ => (closed l u v a).2.2.1),
    minimized (fun _ => worst_iff l u v a),
    minimized (fun _ => lottery_iff l u v a)⟩

theorem jump (r : ℕ) (l : 1 ≤ L) (u : 0 < ε) (a : (n+1:ℝ)*(2*ε) = 1) :
    optimum true r n ≤ Mall r 1 L ε 0 ∧
    Mall r 1 L ε 0 = Mpub r 1 L ε 0 0 ∧
    Mpub r 1 L ε 0 0 ≤ optimum true r (n+1) ∧
    optimum false r n ≤ Domain.Mvol r 1 L ε 0 0 ∧
    Domain.Mvol r 1 L ε 0 0 ≤ Mp r 1 L ε 0 0 ∧
    Mp r 1 L ε 0 0 ≤ Mlot r 1 L ε 0 0 ∧
    Mlot r 1 L ε 0 0 ≤ optimum false r (n+1) := by
  have d : (n:ℝ)*(2*ε) < 1 := by linarith
  have e : 1 < (((n+1:ℕ):ℝ)+1)*(2*ε) := by push_cast; linarith
  have v : ε ≤ 1 := by nlinarith [(show (0:ℝ) ≤ n by positivity)]
  have c := zero_le_one.trans l
  have h : Admissible L ε 0 0 := ⟨l,u,v,le_rfl,zero_le_one,le_rfl,by norm_num⟩
  have z := (result true r (n+1)).1.all l u v e
  have y := (result false r (n+1)).1.lottery l u v e
  have t := min_spec (Q:=Lottery r 1 L ε 0 0) ⟨_,y⟩
  have w := t.worst u.le le_rfl
  have b := min_spec (Q:=Worst r 1 L ε 0 0) ⟨_,w⟩
  have g := (Domain.volume_iff h).mpr (b _ (uniform_prior r))
  have b' := min_spec (Q:=Domain.Budget (Domain.volumeLaw r) 1 L ε 0 0) ⟨_,g⟩
  rw [finite_size_zero]
  exact ⟨(result true r n).2.2.2 _ (all_plan u.le c d (min_spec ⟨_,z⟩)),
    rfl,min_le_code z,(result false r n).2.2.2 _ (volume_plan u.le c d
      ((Domain.volume_iff h).mp b')),min_le_code g,min_le_code w,min_le_code y⟩

end
end Channel.ScalarPlan
