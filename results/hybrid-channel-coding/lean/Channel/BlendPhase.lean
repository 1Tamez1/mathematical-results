import Channel.BlendBound

/-! The mean of the two allowed bins is continuous, even at a floor
discontinuity. Movement over an entire slot has the same bound as
movement across arbitrarily many bin boundaries. -/
namespace Channel.Blend
open Presentation.Mesh
open scoped Classical
noncomputable section

variable {n T i r k S : ℕ} {x y t : ℝ} {a b : Vec r}

def rise (x : ℝ) := max 0 (min 1 x)

lemma bounded (x : ℝ) : rise x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma rise_le (h : x ≤ y+t) (p : 0 ≤ t) : rise x ≤ rise y + t := by
  have b := bounded y
  refine max_le (by linarith [b.1]) ?_
  rcases min_choice (1:ℝ) y with q|q
  · have v : 1 ≤ rise y := q.symm.le.trans (le_max_right _ _)
    exact (min_le_left _ _).trans (by linarith)
  have v : y ≤ rise y := q.symm.le.trans (le_max_right _ _)
  exact (min_le_right _ _).trans (by linarith)

def theta (n T i : ℕ) (x : ℝ) := rise (T*(n*x-bin n x)-i)
def mean (n T i : ℕ) (x : ℝ) := bin n x + theta n T i x

lemma increase (g : i < T) (n : ℕ) (u : 0 ≤ x) (p : 0 ≤ t) (h : x ≤ y+t) :
    mean n T i x ≤ mean n T i y + T*(n*t) := by
  have a : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have b : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have v : (i:ℝ)+1 ≤ T := by exact_mod_cast g
  have l := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T:ℝ)*n)
  have w : 0 ≤ (T:ℝ)*(n*t) := by positivity
  have low : 0 ≤ theta n T i y := (bounded _).1
  have high : theta n T i x ≤ 1 := (bounded _).2
  unfold mean
  rcases lt_trichotomy (bin n x) (bin n y) with q|q|q
  · have j : (bin n x:ℝ)+1 ≤ bin n y := by exact_mod_cast q
    linarith
  · unfold theta
    rw [q,add_assoc]
    exact add_le_add le_rfl (rise_le (by linarith) w)
  have j : (bin n y:ℝ)+1 ≤ bin n x := by exact_mod_cast q
  have l₁ : theta n T i x ≤ T * (n*x-bin n x) := by
    refine max_le ?_ ((min_le_right _ _).trans (sub_le_self _ (Nat.cast_nonneg _)))
    exact mul_nonneg a (sub_nonneg.mpr (bin_start n u))
  have l₂ : 1 - T * ((bin n y:ℝ)+1-n*y) ≤ theta n T i y := by
    apply le_trans _ (le_max_right _ _)
    have z := mul_nonneg a (sub_nonneg.mpr (bin_end n y).le)
    exact le_min (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr j) a,
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr j)]

lemma endpoint (v : 0 ≤ x) (g : tick n T x ≠ i) (j : Bool)
    (e : prob (theta n T i x) j ≠ 0) : bin n x + bit j = shifted n T i x := by
  rcases lt_or_gt_of_ne g with q|q
  · have h : (tick n T x:ℝ)+1 ≤ i := by exact_mod_cast q
    have z : theta n T i x = 0 := max_eq_left
      ((min_le_right _ _).trans (by linarith [tick_end n T x]))
    cases j
    · simp [bit,shifted,extra,not_le.mpr q]
    exact (e z).elim
  have h : (i:ℝ)+1 ≤ tick n T x := by exact_mod_cast q
  have z : theta n T i x = 1 := by
    unfold theta rise
    rw [min_eq_left (by linarith [tick_start n T v]),max_eq_right zero_le_one]
  cases j
  · exact (e (by simp [prob,z])).elim
  simp [bit,shifted,extra,q.le]

def weights (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vec r) :=
  fun i => theta n (k*S) (assign (h i) l) (x i)

lemma valid (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vec r) : Valid (weights n h l x) :=
  fun _ => bounded _

def interpolate (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vec r) (F : (Fin r → ℕ) → ℝ) :=
  blend F (coarse n x) (weights n h l x)

theorem precise (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vec r) (F : (Fin r → ℕ) → ℝ)
    (v : Cube x) (f : l ∉ erased n k h x) :
    interpolate n h l x F = F (stage n h l x) :=
  exact_at _ _ _ (fun i j e => endpoint (v i).1 (safe_tick f i) j e)

theorem near (n : ℕ) (h : Bank S r) (l : Fin k) {C : ℝ} (p : 0 ≤ C)
    (F : (Fin r → ℕ) → ℝ) (g : ∀ q v, F q ≤ F v + C * ∑ i, gap (q i) (v i))
    (v : Cube a) (w : Cube b) (u : 0 ≤ t) (e : Within t a b) :
    interpolate n h l a F ≤ interpolate n h l b F + C * r * n * (k*S:ℕ) * t := by
  refine (estimate F g (valid n h l a) (valid n h l b) _ _).trans (add_le_add le_rfl ?_)
  have q (i : Fin r) : |((coarse n a i:ℝ)+weights n h l a i) -
      ((coarse n b i:ℝ)+weights n h l b i)| ≤ ((k*S:ℕ):ℝ)*(n*t) := by
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add'.mpr (increase (assign_lt (h i) l) n (v i).1 u (e i).1),
      sub_le_iff_le_add'.mpr (increase (assign_lt (h i) l) n (w i).1 u (e i).2)⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => q i)) p).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Channel.Blend
