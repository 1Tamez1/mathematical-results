import Channel.GridRelay

/-! Digit insertion on a separated grid. Bins of the halved clean signal
and an additional base-B digit fit in one coordinate. The subtraction of
the original slope by a factor two pays for extension off the grid. -/
namespace Channel.Regular
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {n r k B M : ℕ} {a L δ t : ℝ} {x y : Vec r}

def points (n r : ℕ) := Set.range (sample (n:=n) (r:=r))

lemma member (i : Point n r) : sample i ∈ points n r := ⟨i,rfl⟩

lemma inside (h : x ∈ points n r) : Cube x := by
  obtain ⟨i,rfl⟩ := h
  exact sample_cube i

lemma spacing (h : x ∈ points n r) (g : y ∈ points n r)
    (u : Within t x y) (b : t < space n) : x = y := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  have v := sample_close u
  rw [Nat.floor_eq_zero.mpr ((lt_div_iff₀ (by positivity)).mp b)] at v
  exact congrArg sample v.zero

structure Wire (r k : ℕ) (L : ℝ) where
  send : Vec r → Vec k
  bound : ∀ ⦃x⦄, Cube x → Cube (send x)
  speed : ∀ ⦃x y t⦄, Cube x → Cube y → 0 ≤ t → Within t x y →
    Within (L*t) (send x) (send y)

lemma wire_extend (l : 0 ≤ L) (f : Vec r → Vec k)
    (b : ∀ x ∈ points n r, Cube (f x))
    (h : ∀ x ∈ points n r, ∀ y ∈ points n r, ∀ t, 0 ≤ t → Within t x y →
      Within (L*t) (f x) (f y)) :
    ∃ W : Wire r k L, ∀ x ∈ points n r, W.send x = f x := by
  let lo (i : Fin k) (x : Vec r) := if x ∈ points n r then f x i else 0
  let hi (i : Fin k) (x : Vec r) := if x ∈ points n r then f x i else 1
  have u (i : Fin k) (x : Vec r) : lo i x ≤ 1 := by
    unfold lo; split
    next hx => exact (b x hx i).2
    exact zero_le_one
  have v (i : Fin k) (x : Vec r) : 0 ≤ hi i x := by
    unfold hi; split
    next hx => exact (b x hx i).1
    exact zero_le_one
  have check (i : Fin k) : Band L (lo i) (hi i) := by
    refine ⟨l,fun x _ => u i x,fun x _ => v i x,?_⟩
    intro x y t _ _ p w
    have d := mul_nonneg l p
    by_cases q : x ∈ points n r
    · by_cases s : y ∈ points n r
      · simpa only [lo,hi,if_pos q,if_pos s] using (h x q y s t p w i).1
      simp only [hi,if_neg s]
      exact (u i x).trans (le_add_of_nonneg_right d)
    simp only [lo,if_neg q]
    exact add_nonneg (v i y) d
  let W : Wire r k L := {
    send := fun x i => envelope L (lo i) x
    bound := fun _ _ i => (check i).range _
    speed := fun _ _ _ _ _ p w i => ⟨(check i).lip p w,(check i).lip p w.flip⟩ }
  refine ⟨W,fun x hx => ?_⟩
  ext i
  have q := (check i).select (inside hx)
  simp only [lo,hi,if_pos hx] at q
  exact le_antisymm q.2 q.1

def index (δ z : ℝ) (i : Fin B) : ℕ :=
  B * ⌊z / (8*δ*B)⌋₊ + i.val

def level (δ z : ℝ) (i : Fin B) : ℝ := 4 * δ * index δ z i

lemma level_estimate (d : 0 < δ) (b : 16*δ*B ≤ a) (e : a ≤ 1) {z : ℝ}
    (v : 0 ≤ z ∧ z ≤ 1) (i : Fin B) :
    (0 ≤ level δ z i ∧ level δ z i ≤ 1) ∧
    z/2 ≤ level δ z i + a/4 ∧ level δ z i ≤ z/2 + a/4 := by
  have m : (i.val:ℝ) < B := by exact_mod_cast i.isLt
  have p := i.pos
  have w := Modulus.rounded (show 0 < 8*δ*B by positivity) v.1
  simp only [level,index,Nat.cast_add,Nat.cast_mul]
  have q : (0:ℝ) ≤ i.val := by positivity
  have z₀ : (0:ℝ) ≤ ⌊z / (8*δ*B)⌋₊ := by positivity
  refine ⟨⟨by positivity,?_⟩,?_,?_⟩ <;>
    linarith [w.1,w.2,mul_lt_mul_of_pos_left m d,mul_nonneg d.le q,v.2]

lemma levels_unique (d : 0 < δ) {z z' : ℝ} {i j : Fin B}
    (u : level δ z i ≤ level δ z' j + (δ+δ))
    (v : level δ z' j ≤ level δ z i + (δ+δ)) :
    level δ z i = level δ z' j ∧ i = j := by
  have eq : index δ z i = index δ z' j := by
    unfold level at u v
    rcases lt_trichotomy (index δ z i) (index δ z' j) with a|a|a
    · have h : (index δ z i:ℝ) + 1 ≤ index δ z' j := by exact_mod_cast a
      linarith [mul_le_mul_of_nonneg_left h d.le]
    · exact a
    have h : (index δ z' j:ℝ) + 1 ≤ index δ z i := by exact_mod_cast a
    linarith [mul_le_mul_of_nonneg_left h d.le]
  refine ⟨by rw [level,level,eq],Fin.ext ?_⟩
  have h := congrArg (· % B) eq
  simpa only [index,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h

/-- Equal noisy readings recover both the digit and a common reading
for the old channel. In the case B = 1 the old signal is kept verbatim. -/
theorem insert_digits (C : RealCode r k M L) (l : 0 ≤ L)
    (d : 0 < δ) (e : δ ≤ a) (u : a ≤ 1) (tag : Vec r → Fin k → Fin B)
    (cost : B = 1 ∨ 16*δ*B ≤ a ∧ a ≤ L*space n) :
    ∃ W : Wire r k L, ∀ x ∈ points n r, ∀ y ∈ points n r, ∀ z,
      Within δ (W.send x) z → Within δ (W.send y) z →
      tag x = tag y ∧ ∃ w, Within a (C.analog x) w ∧ Within a (C.analog y) w := by
  rcases cost with eq|⟨b,w⟩
  · subst B
    refine ⟨⟨C.analog,fun _ v => C.bounded v,fun _ _ _ a b => C.lip a b⟩,?_⟩
    intro x _ y _ z p q
    refine ⟨Subsingleton.elim _ _,z,?_,?_⟩
    · change Within δ (C.analog x) z at p
      intro i
      constructor <;> linarith [(p i).1,(p i).2]
    change Within δ (C.analog y) z at q
    intro i
    constructor <;> linarith [(q i).1,(q i).2]
  let f (x : Vec r) (i : Fin k) := level δ (C.analog x i) (tag x i)
  have est (x) (hx : x ∈ points n r) (i) :=
    level_estimate d b u (C.bounded (inside hx) i) (tag x i)
  have speed : ∀ x ∈ points n r, ∀ y ∈ points n r, ∀ t, 0 ≤ t →
      Within t x y → Within (L*t) (f x) (f y) := by
    intro x hx y hy t pt v
    rcases lt_or_ge t (space n) with t'|t'
    · rw [spacing hx hy v t']
      exact Within.self _ (mul_nonneg l pt)
    have h := w.trans (mul_le_mul_of_nonneg_left t' l)
    intro i
    have q := C.lip (inside hx) (inside hy) pt v i
    have j := (est _ hx i).2
    have s := (est _ hy i).2
    unfold f
    constructor <;> linarith [j.1,j.2,s.1,s.2,q.1,q.2]
  obtain ⟨W,hw⟩ := wire_extend l f (fun x hx i => (est x hx i).1) speed
  refine ⟨W,?_⟩
  intro x hx y hy z p q
  have g := p.triangle q
  rw [hw x hx,hw y hy] at g
  have h (i) := levels_unique d (g i).1 (g i).2
  refine ⟨funext (fun i => (h i).2),C.analog x,Within.self _ (d.le.trans e),?_⟩
  intro i
  have j := (est _ hx i).2
  have s := (est _ hy i).2
  constructor <;> linarith [(h i).1,j.1,j.2,s.1,s.2]

end
end Channel.Regular
