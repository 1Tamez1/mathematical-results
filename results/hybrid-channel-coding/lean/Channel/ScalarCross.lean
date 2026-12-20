import Channel.ScalarLines

/-! A level outside the union of the bad images has only good crossings
on every chord. Hausdorff one-measure on the line is Lebesgue measure. -/
namespace Channel.Scalar
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r n q M : ℕ} {u : Vec r} {a b : Grid r (n+1)} {E : Set (Vec r)}
  {ε L : ℝ} {C : RealCode r 1 M L}

def value (C : RealCode r 1 M L) (x : Vec r) := C.analog x 0

def badLevels (C : RealCode r 1 M L) (E : Set (Vec r)) (u : Vec r)
    (a b : Grid r q) :=
  (value C ∘ chord u a b) '' {t ∈ Set.Icc (0:ℝ) 1 | chord u a b t ∈ E}

lemma chord_lip (C : RealCode r 1 M L) (l : 0 ≤ L)
    (v : u ∈ little n r) (a b : Grid r (n+1)) :
    LipschitzOnWith ⟨L,l⟩ (value C ∘ chord u a b) (Set.Icc (0:ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have g := C.lip (unit_cube (chord_in v hs)) (unit_cube (chord_in v ht)) dist_nonneg
    (chord_close (a:=a) (b:=b) v s t) 0
  rw [Real.dist_eq]
  change |C.analog (chord u a b s) 0 - C.analog (chord u a b t) 0| ≤ L * dist s t
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma chord_null (C : RealCode r 1 M L) (l : 0 ≤ L)
    (v : u ∈ little n r) (z : ∀ᵐ t : ℝ ∂volume, chord u a b t ∉ E) :
    volume (badLevels C E u a b) = 0 := by
  let S := {t ∈ Set.Icc (0:ℝ) 1 | chord u a b t ∈ E}
  have e : volume S = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp z)
    intro t ht
    exact fun h => h ht.2
  have f := (chord_lip C l v a b).mono (show S ⊆ Set.Icc (0:ℝ) 1 from fun _ h => h.1)
  have g := f.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real,e,mul_zero] at g
  exact nonpos_iff_eq_zero.mp g

lemma good_crossing {t : ℝ} (l : 0 ≤ L) (v : u ∈ little n r)
    (h : ∀ x ∈ little 0 r, x ∉ E → C.Good ε 0 x)
    (z : t ∉ badLevels C E u a b)
    (p : value C (vertex u a) < t) (w : t ≤ value C (vertex u b)) :
    ∃ x : Vec r, C.Good ε 0 x ∧ value C x = t ∧
      ∀ i, a i = b i → x i = vertex u a i := by
  have f := intermediate_value_Icc zero_le_one (chord_lip C l v a b).continuousOn
  have g : t ∈ Set.Icc ((value C ∘ chord u a b) 0) ((value C ∘ chord u a b) 1) := by
    simp only [Function.comp_apply,chord_zero,chord_one,Set.mem_Icc]
    exact ⟨p.le,w⟩
  obtain ⟨s,hs,e⟩ := f g
  exact ⟨chord u a b s,h _ (chord_in v hs) (fun d => z ⟨s,⟨hs,d⟩,e⟩),e,
    fun _ e => chord_fixed e s u⟩

lemma indistinguishable {x y : Vec r} (v : C.Good ε 0 x) (w : C.Good ε 0 y)
    (e : value C x = value C y) (m : C.digital x = C.digital y) : Within (2*ε) x y := by
  have eq : C.analog x = C.analog y := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact e
  have g := v _ (Within.self _ le_rfl)
  rw [m,eq] at g
  rw [two_mul]
  exact g.triangle (w _ (Within.self _ le_rfl))

lemma separated (h : 2*ε < 1 / (q:ℝ)) {a b : Grid r q} {i : Fin r}
    (v : vertex u a i ≤ vertex u b i + 2*ε) (w : vertex u b i ≤ vertex u a i + 2*ε) :
    a i = b i := by
  have qpos : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (a i).isLt
  have g : ((a i).val:ℝ)/q < ((b i).val:ℝ)/q + 1/q := by
    unfold vertex at v
    linarith
  have f : ((b i).val:ℝ)/q < ((a i).val:ℝ)/q + 1/q := by
    unfold vertex at w
    linarith
  rw [← add_div,div_lt_div_iff_of_pos_right qpos] at g f
  apply Fin.ext
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast g))
    (Nat.le_of_lt_succ (by exact_mod_cast f))

end
end Channel.Scalar
