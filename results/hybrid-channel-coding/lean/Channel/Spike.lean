import Channel.GaugeOrders

/-! A single continuous monotone example with oscillating initial
ratios. The value at selected distances can be arbitrarily larger than
the modulus that any admissible function can actually realize. -/
namespace Channel.Modulus.Spike
open Filter Set
open scoped Classical Topology
noncomputable section

def eps : ℕ → ℝ
  | 0 => 1/2
  | n+1 => eps n ^ 2 / 2

lemma first (n : ℕ) : 0 < eps n ∧ eps n ≤ 1/2 := by
  induction n with
  | zero => norm_num [eps]
  | succ n ih =>
    rw [eps]
    have a := ih.1
    exact ⟨by positivity,by nlinarith [ih.2]⟩

lemma decrease (n : ℕ) : eps (n+1) ≤ eps n / 2 := by
  rw [eps]
  nlinarith [(first n).1,(first n).2]

lemma decreasing : StrictAnti eps :=
  strictAnti_nat_of_succ_lt (fun n => (decrease n).trans_lt (half_lt_self (first n).1))

lemma tends : Tendsto eps atTop (𝓝[>] 0) := by
  have g : ∀ n : ℕ, eps n ≤ (1/2)^n := by
    intro n
    induction n with
    | zero => norm_num [eps]
    | succ n h =>
      rw [pow_succ]
      linarith [decrease n]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => (first n).1)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (fun n => (first n).1.le) g

def ramp (n : ℕ) (x : ℝ) :=
  max 0 (min (eps n) (2 * (x-eps (n+1)) / eps n))

def value (x : ℝ) := max x (⨆ i : ℕ, ramp i x)

def cut : ℕ → ℝ → ℝ
  | 0, x => max x 0
  | n+1, x => max (cut n x) (ramp n x)

lemma ramp_range (n : ℕ) (x : ℝ) : 0 ≤ ramp n x ∧ ramp n x ≤ eps n :=
  ⟨le_max_left _ _,max_le (first n).1.le (min_le_left _ _)⟩

lemma inactive {n : ℕ} {x : ℝ} (b : x ≤ eps (n+1)) : ramp n x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (first n).1.le

lemma above (x : ℝ) : x ≤ value x := le_max_left _ _

lemma attained (n : ℕ) (x : ℝ) : ramp n x ≤ value x := by
  refine le_trans (le_ciSup (f:=fun i => ramp i x) ⟨1/2,?_⟩ n) (le_max_right _ _)
  rintro _ ⟨i,rfl⟩
  exact (ramp_range _ _).2.trans (first i).2

lemma mono : Monotone value := by
  intro x y g
  refine max_le (g.trans (above _)) (ciSup_le fun i => le_trans ?_ (attained i y))
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (by linarith) (first _).1.le))

lemma cut_cont (n : ℕ) : Continuous (cut n) := by
  induction n with
  | zero => exact continuous_id.max continuous_const
  | succ n ih => exact ih.max (show Continuous (ramp n) from by unfold ramp; fun_prop)

lemma bracket (n : ℕ) (x : ℝ) : 0 ≤ cut n x ∧ x ≤ cut n x ∧ cut n x ≤ value x := by
  induction n with
  | zero =>
    exact ⟨le_max_right _ _,le_max_left _ _,max_le (above x)
      ((ramp_range 0 x).1.trans (attained 0 x))⟩
  | succ n ih =>
    exact ⟨ih.1.trans (le_max_left _ _),ih.2.1.trans (le_max_left _ _),
      max_le ih.2.2 (attained _ _)⟩

lemma included {i n : ℕ} (h : i < n) (x : ℝ) : ramp i x ≤ cut n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff.mp h with e
    rcases e.eq_or_lt with u|u
    · subst i; exact le_max_right _ _
    exact (ih u).trans (le_max_left _ _)

lemma uniform_approx : TendstoUniformly cut value atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun d p => ?_
  have h := tendsto_nhdsWithin_iff.mp tends |>.1
  filter_upwards [h.eventually (gt_mem_nhds p)] with n g
  intro x
  have v := bracket n x
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr v.2.2)]
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr ?_) (show eps n < d from g)
  have f : cut n x ≤ cut n x + eps n := le_add_of_nonneg_right (first n).1.le
  refine max_le (v.2.1.trans f) (ciSup_le ?_)
  intro i
  rcases lt_or_ge i n with e|e
  · exact (included e x).trans f
  exact (ramp_range _ _).2.trans ((decreasing.antitone e).trans (le_add_of_nonneg_left v.1))

theorem continuous : Continuous value :=
  uniform_approx.continuous (Eventually.of_forall cut_cont)

lemma trough (n : ℕ) : value (eps n) = eps n := by
  apply max_eq_left
  refine ciSup_le fun i => ?_
  rcases lt_or_ge i n with h|h
  · rw [inactive (decreasing.antitone h)]
    exact (first _).1.le
  exact (ramp_range _ _).2.trans (decreasing.antitone h)

lemma high (n : ℕ) : eps n ≤ value (eps n ^ 2) := by
  refine le_trans ?_ (attained n _)
  refine le_trans (le_min le_rfl ?_) (le_max_right _ _)
  rw [le_div_iff₀ (first _).1,show eps (n+1) = eps n ^ 2 / 2 from rfl]
  linarith

theorem gauge : Gauge value := by
  refine ⟨max_eq_left (ciSup_le fun i => (inactive (first (i+1)).1.le).le),
    mono.monotoneOn _,?_⟩
  intro a u
  obtain ⟨n,h⟩ := ((tendsto_nhdsWithin_iff.mp tends).1.eventually (gt_mem_nhds u)).exists
  exact ⟨eps n,⟨(first n).1,(first n).2.trans (by norm_num)⟩,(trough n).trans_lt h⟩

end
end Channel.Modulus.Spike
