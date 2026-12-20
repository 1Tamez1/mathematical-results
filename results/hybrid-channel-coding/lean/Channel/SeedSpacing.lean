import Channel.FiniteSeed

/-! A short finite shift family for the noiseless scalar code with
positive failure probability. A fixed input coordinate can approach a
wall under at most one retained shift. -/
namespace Channel.Ray
open Presentation.Mesh MeasureTheory Finset Fold
open scoped Classical
noncomputable section

variable {r n P : ℕ} {a L ε p : ℝ}

def phase (j : Fin P) : ℝ := j.val / (2*(P:ℝ))
def width (P : ℕ) : ℝ := 1 / (8*(P:ℝ))
def margin (n P : ℕ) : ℝ := width P / n

lemma phase_bounds (j : Fin P) : 0 ≤ phase j ∧ phase j < 1/2 := by
  have t := Fin.pos j
  refine ⟨by unfold phase; positivity,?_⟩
  rw [phase,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (j.val:ℝ) < P by exact_mod_cast j.isLt]

lemma phase_spaced {i j : Fin P} (d : phase i ≤ phase j + 2 * width P) :
    i ≤ j := by
  have t := Fin.pos i
  have e := (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (2:ℝ)*P))
  have g : width P * (2*(P:ℝ)) = 1/4 := by unfold width; field_simp; ring
  rw [add_mul,mul_assoc,g,phase,phase,div_mul_cancel₀ _ (by positivity),
    div_mul_cancel₀ _ (by positivity)] at e
  have b : (i.val:ℝ) < j.val+1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast b)

lemma wave_close {x w : ℝ} (t : wave x ≤ w) :
    ∃ b : ℤ, |x - b| ≤ w := by
  have q := Int.fract_add_floor x
  rcases min_le_iff.mp t with h|h
  · exact ⟨⌊x⌋,abs_le.mpr ⟨by linarith [Int.fract_nonneg x],by linarith⟩⟩
  refine ⟨⌊x⌋+1,?_⟩
  rw [Int.cast_add,Int.cast_one]
  exact abs_le.mpr ⟨by linarith, by linarith [Int.fract_lt_one x]⟩

lemma one_phase (x : ℝ) {i j : Fin P} (u : wave (x + phase i) ≤ width P)
    (v : wave (x + phase j) ≤ width P) : i = j := by
  obtain ⟨a,t⟩ := wave_close u
  obtain ⟨b,w⟩ := wave_close v
  obtain ⟨ta,tb⟩ := abs_le.mp t
  obtain ⟨wa,wb⟩ := abs_le.mp w
  have q := Fin.pos i
  have l : width P ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by
      linarith [show (1:ℝ) ≤ P by exact_mod_cast q])
  obtain ⟨fi,gi⟩ := phase_bounds i
  obtain ⟨fj,gj⟩ := phase_bounds j
  have s : (a:ℝ) < b+1 := by linarith
  have e : (b:ℝ) < a+1 := by linarith
  have f : a < b+1 := by exact_mod_cast s
  have g : b < a+1 := by exact_mod_cast e
  have z : a = b := by omega
  subst a
  exact le_antisymm (phase_spaced (by linarith)) (phase_spaced (by linarith))

variable [Nonempty (Fin r)]

lemma seed_count (u : 0 < n) (x : Vec r) (P : ℕ) :
    (univ.filter (fun j : Fin P => height n (phase j) x ≤ margin n P)).card ≤ r := by
  let f (j : Fin P) := nearest n (phase j) x
  let S := univ.filter (fun j : Fin P => height n (phase j) x ≤ margin n P)
  have w (j) (h : j ∈ S) : wave (n*x (f j) + phase j) ≤ width P := by
    have e := (mem_filter.mp h).2
    exact (div_le_div_iff_of_pos_right (show (0:ℝ)<n by positivity)).mp e
  have g : Set.InjOn f S := by
    intro i hi j hj t
    have a := w i hi
    rw [t] at a
    exact one_phase _ a (w j hj)
  exact (card_le_card_of_injOn f (fun _ _ => mem_univ _) g).trans_eq
    ((card_univ).trans (Fintype.card_fin r))

omit [Nonempty (Fin r)] in
lemma finite_scalar (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 < p) (e : p ≤ 1) :
    ∃ P, Shared r 1 L ε 0 p 1 P ∧ p*P ≤ (r:ℝ)+1 := by
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    exact ⟨1,(no_input _ _ _ l).shared q.le,by simpa using e⟩
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  let P := ⌈(r:ℝ)/p⌉₊
  have t : 0 < P := Nat.ceil_pos.mpr (by positivity)
  have low : (r:ℝ) ≤ p*P := (div_le_iff₀' q).mp (Nat.le_ceil _)
  have high : p*P ≤ (r:ℝ)+1 := by
    have f : (P:ℝ) < (r:ℝ)/p+1 := Nat.ceil_lt_add_one (by positivity)
    have g := mul_lt_mul_of_pos_left f q
    rw [mul_add,mul_div_cancel₀ _ q.ne'] at g
    linarith
  obtain ⟨n,y,_⟩ := levels_bounds u v
  have b : 0 < margin (levels ε) P := by unfold margin width; positivity
  refine ⟨P,⟨t,fun j => scalar r (phase j) n b l,
    fun j => {x | height (levels ε) (phase j) x ≤ margin (levels ε) P},
    fun _ => scalar_legal _ _ _ _,fun _ =>
      measurableSet_le (height_continuous n _).measurable measurable_const,
    fun _ _ _ h => scalar_good n b l y (lt_of_not_ge h).le,?_⟩,high⟩
  intro x _
  refine le_trans (Nat.cast_le.mpr ?_) low
  simpa only [Set.mem_setOf_eq] using seed_count n x P

end
end Channel.Ray
