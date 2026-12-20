import Channel.Modulus

/-! Approximation at the scale p ε. We compensate for the larger error
by sending a residue of the original scalar reading. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r M : ℕ} {ω : ℝ → ℝ} {a L t ε δ p : ℝ} {x y : Vec r}

structure Smooth (C : Code r M ω) (L a : ℝ) where
  report : Vec r → Vec 1
  bound : ∀ ⦃x⦄, Cube x → Cube (report x)
  lip : ∀ ⦃x y t⦄, Cube x → Cube y → 0 ≤ t → Within t x y → Within (L*t) (report x) (report y)
  near : ∀ ⦃x⦄, Cube x → Within a (C.analog x) (report x)

lemma compatible (s : Shape ω) (C : Code r M ω)
    (pt : 0 < t) (u : t ≤ 1) (g : min 1 (ω t) ≤ a) (l : 1 ≤ L) (v : a/t ≤ L)
    (i : Fin 1) :
    Band L (fun x => C.analog x i) (fun x => C.analog x i + a) := by
  have pa : 0 ≤ a := (le_min zero_le_one (s.pos pt u).le).trans g
  have pl := zero_le_one.trans l
  refine ⟨pl,fun _ e => (C.bounded e i).2,fun _ e => add_nonneg (C.bounded e i).1 pa,?_⟩
  intro x y d vx vy pd w
  have e := (C.control vx vy i).1
  have one : C.analog x i ≤ 1 := (C.bounded vx i).2
  have z : 0 ≤ C.analog y i := (C.bounded vy i).1
  have speed : 0 ≤ L*d := mul_nonneg pl pd
  rcases min_le_iff.mp g with h|h
  · linarith
  rcases le_total (dist x y) t with b|b
  · have f := s.mono (show dist x y ∈ Set.Icc (0:ℝ) 1 from ⟨dist_nonneg,b.trans u⟩)
      ⟨pt.le,u⟩ b
    linarith
  have q : ω (dist x y) ≤ L*d :=
    (s.late pt b (cube_dist vx vy)).trans (mul_le_mul
      ((div_le_div_of_nonneg_right h pt.le).trans v) ((within_dist pd).mp w) dist_nonneg pl)
  linarith

def smooth (s : Shape ω) (C : Code r M ω) (pt : 0 < t) (u : t ≤ 1)
    (g : min 1 (ω t) ≤ a) (l : 1 ≤ L) (v : a/t ≤ L) : Smooth C L a where
  report x i := envelope L (fun y => C.analog y i) x
  bound x _ i := (compatible s C pt u g l v i).range x
  lip _ _ _ _ _ d w i := ⟨(compatible s C pt u g l v i).lip d w,
    (compatible s C pt u g l v i).lip d w.flip⟩
  near _ e i := by
    obtain ⟨q,b⟩ := (compatible s C pt u g l v i).select e
    have pa := (le_min zero_le_one (s.pos pt u).le).trans g
    exact ⟨q.trans (le_add_of_nonneg_right pa),b⟩

def toll (a δ : ℝ) := ⌊8*a/δ⌋₊ + 2

lemma toll_valid (d : 0 < δ) (e : δ ≤ a) :
    8*a < (toll a δ:ℝ)*δ ∧ (toll a δ:ℝ)*δ ≤ 10*a := by
  have pa := d.trans_le e
  have b := (le_div_iff₀ d).mp (Nat.floor_le (by positivity : 0 ≤ 8*a/δ))
  have g := (div_lt_iff₀ d).mp (Nat.lt_floor_add_one (8*a/δ))
  rw [toll,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith

def residue (a δ : ℝ) (q : ℕ) : Fin (toll a δ) := ⟨q % toll a δ,Nat.mod_lt _ (by
  unfold toll; omega)⟩

def consistent (a δ : ℝ) (b : Fin (toll a δ)) (i : ℤ) (q : ℕ) :=
  residue a δ q = b ∧ (q:ℝ)*δ ≤ i*a + 4*a ∧ i*a ≤ (q:ℝ)*δ + 4*a

lemma consistent_unique (d : 0 < δ) (e : δ ≤ a)
    {b : Fin (toll a δ)} {i : ℤ} {q q' : ℕ}
    (h : consistent a δ b i q) (h' : consistent a δ b i q') : q = q' := by
  have g := (toll_valid d e).1
  apply mod_close (B:=toll a δ) (congrArg Fin.val (h.1.trans h'.1.symm))
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    apply lt_of_mul_lt_mul_right _ d.le
    linarith [h.2.1,h'.2.2]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_add]
  apply lt_of_mul_lt_mul_right _ d.le
  linarith [h'.2.1,h.2.2]

def restore (a δ : ℝ) (b : Fin (toll a δ)) (i : ℤ) : ℕ :=
  if v : ∃ q, consistent a δ b i q then v.choose else 0

lemma restore_eq (d : 0 < δ) (e : δ ≤ a) {b : Fin (toll a δ)} {i : ℤ} {q : ℕ}
    (h : consistent a δ b i q) : restore a δ b i = q := by
  have t := Exists.intro _ h
  rw [restore,dif_pos t]
  exact consistent_unique d e t.choose_spec h

lemma rounded (d : 0 < δ) {v : ℝ} (p : 0 ≤ v) :
    (⌊v/δ⌋₊:ℝ)*δ ≤ v ∧ v < (⌊v/δ⌋₊:ℝ)*δ+δ := by
  refine ⟨(le_div_iff₀ d).mp (Nat.floor_le (by positivity)),?_⟩
  have g := (div_lt_iff₀ d).mp (Nat.lt_floor_add_one (v/δ))
  rwa [add_mul,one_mul] at g

end
end Channel.Modulus

