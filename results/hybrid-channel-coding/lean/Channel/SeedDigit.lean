import Channel.SeedSpacing
import Channel.ExactGrid

/-! A clean scalar carries a whole grid label and one further continuous
coordinate. The cap by distance to the walls permits use of a different
label on every cell. Each column has its own shift. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Ray
open scoped Classical
noncomputable section

variable {n d : ℕ} {a s ε δ u v z t : ℝ} {x y : Vec d}

def address (n d : ℕ) : Digital.Digits n d ≃ Fin ((n+1)^d) :=
  Fintype.equivFinOfCardEq (by simp [Digital.Digits])

def index (n : ℕ) (c : Label d) : ℕ :=
  (address n d (fun i => ⟨min n (c i).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩)).val

def invert (n d : ℕ) (b : ℕ) : Label d :=
  if h : b < (n+1)^d then fun i => ((address n d).symm ⟨b,h⟩ i).val else 0

lemma index_lt (n : ℕ) (c : Label d) : index n c < (n+1)^d := Fin.isLt _

lemma invert_index (n : ℕ) (w : 0 ≤ a ∧ a < 1/2) (h : Cube x) :
    invert n d (index n (label n a x)) = label n a x := by
  funext i
  have b : 0 ≤ phaseAt n a x i := add_nonneg (mul_nonneg (by positivity) (h i).1) w.1
  have f : phaseAt n a x i < (n:ℝ)+1 :=
    add_lt_add_of_le_of_lt (mul_le_of_le_one_right (by positivity) (h i).2) (by linarith)
  have g : label n a x i < (n:ℤ)+1 := Int.floor_lt.mpr (by push_cast; exact f)
  have e := Int.toNat_le.mpr (Int.lt_add_one_iff.mp g)
  rw [invert,dif_pos (index_lt _ _)]
  simp only [index,Fin.eta,Equiv.symm_apply_apply,min_eq_right e]
  exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr b)

/-- A guard interval on either side of the permissible fractional payload. -/
def extract (s z : ℝ) : ℕ := ⌊(z/s + 1/2)/2⌋₊

def part (s z : ℝ) : ℝ := z/s - 2*extract s z

lemma extract_meas (s : ℝ) : Measurable (extract s) :=
  (((measurable_id.div_const s).add_const (1/2)).div_const (2:ℝ)).nat_floor

lemma part_meas (s : ℝ) : Measurable (part s) :=
  (measurable_id.div_const s).sub
    ((show Measurable (fun i : ℕ => 2*(i:ℝ)) from Measurable.of_discrete).comp (extract_meas s))

lemma parse (b : ℕ) (e : ε ≤ 1) (f : 0 < s) (h : 0 ≤ u ∧ u ≤ 1)
    (w : δ ≤ s*ε/4) (q : s*(2*b+u) ≤ z+δ) (j : z ≤ s*(2*b+u)+δ) :
    extract s z = b ∧ u ≤ part s z + ε ∧ part s z ≤ u + ε := by
  have lo : 2*b+u-ε/4 ≤ z/s := (le_div_iff₀ f).mpr (by linarith)
  have hi : z/s ≤ 2*b+u+ε/4 := (div_le_iff₀ f).mpr (by linarith)
  have r : extract s z = b := (Nat.floor_eq_iff (by linarith : 0 ≤ (z/s+1/2)/2)).mpr
    ⟨by linarith,by linarith⟩
  rw [part,r]
  exact ⟨rfl,by linarith,by linarith⟩

variable [Nonempty (Fin d)]

def column (n : ℕ) (a s : ℝ) (x : Vec d) (u : ℝ) :=
  min (height n a x) (s*(2*index n (label n a x)+u))

lemma column_bounds (b : 0 < n) (a : ℝ) (f : 0 ≤ s) (x : Vec d) (l : 0 ≤ u) :
    0 ≤ column n a s x u ∧ column n a s x u ≤ height n a x :=
  ⟨le_min (height_box b a x).1 (by positivity),min_le_left _ _⟩

lemma column_move (b : 0 < n) (a : ℝ) (f : 0 ≤ s) (g : s ≤ 1) (l : 0 ≤ v)
    (p : 0 ≤ t) (w : Within t x y) (q : u ≤ v+t) :
    column n a s x u ≤ column n a s y v + t := by
  by_cases e : label n a x = label n a y
  · rw [column,column,e,← min_add_add_right]
    refine min_le_min (height_move b a w) ?_
    linarith [mul_le_mul_of_nonneg_left q f,mul_le_of_le_one_left p g]
  exact (min_le_left _ _).trans ((height_across b w e).trans
    (le_add_of_nonneg_left (column_bounds b a f y l).1))

lemma column_decode (b : 0 < n) (g : 1 ≤ n*ε) (e : ε ≤ 1) (f : 0 < s)
    (w : 0 ≤ a ∧ a < 1/2) (h : Cube x) (l : 0 ≤ u ∧ u ≤ 1)
    (v : s * (2 * ((n+1:ℕ):ℝ)^d) ≤ height n a x)
    (m : δ ≤ s*ε/4) (q : column n a s x u ≤ z+δ) (j : z ≤ column n a s x u+δ) :
    Within ε x (corner n a (invert n d (extract s z))) ∧
      u ≤ part s z+ε ∧ part s z ≤ u+ε := by
  have r : (index n (label n a x):ℝ)+1 ≤ ((n+1:ℕ):ℝ)^d := by
    exact_mod_cast index_lt n (label n a x)
  have t : s*(2*index n (label n a x)+u) ≤ height n a x :=
    (mul_le_mul_of_nonneg_left (by linarith : 2*index n (label n a x)+u ≤
      2*((n+1:ℕ):ℝ)^d) f.le).trans v
  rw [column,min_eq_right t] at q j
  obtain ⟨y,hz⟩ := parse _ e f l m q j
  rw [y,invert_index n w h]
  exact ⟨corner_close a x b g,hz⟩

end
end Channel.Seed
