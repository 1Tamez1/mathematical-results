import Channel.ScalarSpacings

/-! All criteria on the probability simplex, including the requirement
that the reconstruction is itself a probability vector for all readings. -/
namespace Channel.ScalarQuery
open MeasureTheory Presentation.Mesh Query Simplex
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {m r M : ℕ} {ε δ p D : ℝ}

def Returns (F : Code (task r) M ω) :=
  ∀ j b z, F.decode j b z ∈ probabilities r

def Exact (r : ℕ) (ω : ℝ → ℝ) (ε δ : ℝ) (M : ℕ) :=
  ∃ F : Code (task r) M ω, Returns F ∧ ∀ x ∈ probabilities r, Good F ε δ x

def Strict (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∀ μ, Query.Prior (task r) μ →
  ∃ F : Code (task r) M ω, Returns F ∧
    ∃ E, MeasurableSet E ∧ μ.real E ≤ p ∧ ∀ x ∈ probabilities r, x ∉ E → Good F ε δ x

lemma Strict.worst (w : Strict r ω ε δ p M) : Worst (task r) ω ε δ p M := by
  intro μ u
  obtain ⟨F,_,g⟩ := w _ u
  exact ⟨F,g⟩

lemma returns (s : Modulus.Shape ω) (F : Modulus.Code r M ω) :
    Returns (report (chart r) F s) := fun _ _ _ => restore_in _

lemma to_exact (s : Modulus.Shape ω) (u : 0 ≤ ε)
    (w : Modulus.All r ω (ε/(r+1:ℝ)) δ M) : Exact r ω ε δ (1*M) := by
  obtain ⟨F,g⟩ := w
  exact ⟨_,returns s F,fun x v => report_good (chart r) s F (by positivity) u v
    (g _ ((chart r).mem x v))⟩

lemma to_strict (s : Modulus.Shape ω) (u : 0 ≤ ε)
    (w : Modulus.Worst r ω (ε/(r+1:ℝ)) δ p M) : Strict r ω ε δ p (1*M) := by
  intro μ prior
  obtain ⟨F,E,b,z,g⟩ := w _ ((chart r).law prior)
  exact ⟨_,returns s F,(chart r).feature ⁻¹' E,(chart r).feature_meas b,
    (prob_event (chart r).feature_meas b).trans_le z,
    fun x v t => report_good (chart r) s F (by positivity) u v (g _ ((chart r).mem x v) t)⟩

def toll (r : ℕ) (D : ℝ) := stretch r * ((r+1:ℝ)^r * (D * count r))

lemma fixed_bill (s : Modulus.Shape ω) (h : Admissible 1 ε δ p)
    (down : ∀ a b, Admissible 1 a b p →
      Order (Modulus.Uniform (1+m) ω a b p) (Modulus.total m ω a b p) D)
    (g : Fixed (task (1+m)) (law (1+m)) ω ε δ p M) :
    Modulus.total m ω ε δ p ≤ toll (1+m) D * M := by
  let r := 1+m
  let t := min 1 (((r:ℝ)+1)*ε)
  have st := stretch_one r
  have ps := stretch_pos r
  have a := h.acc
  have d := h.noise
  have b : Admissible 1 t (δ/stretch r) p := ⟨le_rfl,lt_min zero_lt_one (by positivity),
    min_le_left _ _,by positivity,(div_le_one ps).mpr (h.bounded.trans st),h.risk,h.half⟩
  have z := (down t _ b).1 _ (simplex_lower s a.le d g)
  have w := Modulus.total_stable m s b.noise h.risk (h.half.trans (by norm_num))
    a h.coarse b.acc b.coarse (by simp : (1:ℝ) ≤ r+1) (show t ≤ ((r:ℝ)+1)*ε from min_le_right _ _)
  have f := Modulus.total_shrink m (ω:=ω) (p:=p) a h.coarse d st
  refine f.trans ((mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left z
    (by positivity))) ps.le).trans_eq ?_)
  rw [Nat.cast_mul,toll]
  dsimp only [r]
  ring

theorem simplex_orders (m : ℕ) :
    let r := 1+m
    ∃ K : ℝ, Comparable (task r) m (law r) K ∧
      ∀ ω, Modulus.Shape ω → ∀ ε δ p, Admissible 1 ε δ p →
        Order (Exact r ω ε δ) (Modulus.full m ε δ) K ∧
        Order (Strict r ω ε δ p) (Modulus.total m ω ε δ p) K := by
  let r := 1+m
  obtain ⟨D,a,h⟩ := Modulus.total_orders m
  let J := (r:ℝ)+1
  let Q := Query.cost r 1 D J J
  let K := max Q (toll r D)
  have pQ : 1 ≤ Q := Query.cost_one _ _ _ _ _
  have j : 1 ≤ J := by simp [J]
  have b : Q ≤ K := le_max_left _ _
  have est (ω : ℝ → ℝ) (s : Modulus.Shape ω) (ε δ p : ℝ) (ok : Admissible 1 ε δ p) :
      Order (Exact r ω ε δ) (Modulus.full m ε δ) K ∧
      Order (Strict r ω ε δ p) (Modulus.total m ω ε δ p) K := by
    have u := ok.acc
    have v := ok.coarse
    have f : 0 ≤ Modulus.full m ε δ := (by positivity : 0 ≤ (1/ε)^m).trans
      (le_max_left _ _)
    have z := zero_le_one.trans (Modulus.total_one m ω u v δ p)
    have base := fun (t : ℝ) (g : 0 < t) (w : t ≤ 1) => h ω s t δ p (Query.shifted ok g w)
    have l := zero_le_one.trans j
    refine ⟨Order.grow ?_ f b,Order.grow ?_ z b⟩
    · refine Modulus.transport (ε:=ε) (T:=fun t => Modulus.full m t δ)
        (F:=fun t => Modulus.All r ω t δ) (F':=fun t => Modulus.All r ω t δ)
        (Modulus.full_stable m ok.noise) f u v a j j
        (fun t g w => (base t g w).1) (fun t g w => (base t g w).1) ?_
        (fun _ x => to_exact s u.le x)
      rintro M ⟨F,_,g⟩
      exact all_down (Simplex.slice r) s l u.le ⟨F,g⟩
    exact Modulus.transport (ε:=ε) (T:=fun t => Modulus.total m ω t δ p)
      (F:=fun t => Modulus.Uniform r ω t δ p) (F':=fun t => Modulus.Worst r ω t δ p)
      (Modulus.total_stable m s ok.noise ok.risk (ok.half.trans (by norm_num))) z u v a j j
      (fun t g w => (base t g w).2.2) (fun t g w => (base t g w).2.1)
      (fun _ x => fixed_down (Simplex.slice r) s l u.le
        (x.worst _ ((Simplex.slice r).prior (uniform_prior r)))) (fun _ x => to_strict s u.le x)
  refine ⟨K,⟨pQ.trans b,law_prior _,?_⟩,est⟩
  intro ω s ε δ p ok
  have inv : ∀ M, Fixed (task r) (law r) ω ε δ p M →
      Modulus.total m ω ε δ p ≤ K*M :=
    fun M g => (fixed_bill s ok (fun t z q => (h _ s _ _ _ q).2.2) g).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨⟨_,A,⟨F,_,good⟩,ca⟩,_,B,w,cb⟩ := est ω s ε δ p ok
  refine ⟨⟨?_,A,⟨F,good⟩,ca⟩,⟨fun M q => inv _ (q _ (law_prior r)),B,w.worst,cb⟩,
    inv,B,w.worst _ (law_prior r),cb⟩
  intro M g
  have u := ok.acc
  have z : 0 ≤ Modulus.full m ε δ := (by positivity : 0 ≤ (1/ε)^m).trans (le_max_left _ _)
  have t := fun (e : ℝ) (pe : 0 < e) (be : e ≤ 1) =>
    (h ω s e δ p (Query.shifted ok pe be)).1
  have o : Order (All (task r) ω ε δ) (Modulus.full m ε δ) Q :=
    Modulus.transport (ε:=ε) (T:=fun t => Modulus.full m t δ)
      (F:=fun t => Modulus.All r ω t δ) (F':=fun t => Modulus.All r ω t δ)
      (Modulus.full_stable m ok.noise) z u ok.coarse a j j t t
      (fun _ y => all_down (Simplex.slice r) s (zero_le_one.trans j) u.le y)
      (fun _ y => all_up (chart r) s (zero_lt_one.trans_le j) u.le y)
  exact (o.grow z b).1 _ g

theorem simplex_one (r : ℕ) (s : Modulus.Shape ω) (u : 0 < ε) (v : ε ≤ 1) (b : 0 ≤ p)
    (q : 0 < p ∨ Modulus.Steep ω) :
    Strict r ω ε 0 p 1 ∧ minimum (Strict r ω ε 0 p) = 1 := by
  have j : 0 < (r:ℝ)+1 := by positivity
  have t : ε/(r+1:ℝ) ≤ 1 := (div_le_one j).mpr (v.trans (by simp))
  have g : Modulus.Worst r ω (ε/(r+1:ℝ)) 0 p 1 := by
    rcases q with e|e
    · exact (Modulus.positive_exception s r (div_pos u j) t e).1
    exact (Modulus.infinite_zero s e r (div_pos u j) t b).1
  have z : Strict r ω ε 0 p 1 := to_strict s u.le g
  exact ⟨z,single_message z (fun _ x => one (law_prior r) x.worst)⟩

end
end Channel.ScalarQuery
