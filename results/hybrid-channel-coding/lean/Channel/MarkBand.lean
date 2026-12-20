import Channel.Mark

/-! A small analog increment records the ternary mark on each surviving
channel. Its value on interrupted channels is chosen by a cone extension.
Averaging with the original signal respects both the speed and the range. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n k m S B : ℕ} {l : Fin k} {h : Bank S (k+m)}
  {x y : Vec (k+m)} {δ L t : ℝ}

def inflation (m : ℕ) : ℝ := 4*3^m
def step (m : ℕ) (δ : ℝ) : ℝ := 4*(inflation m * δ)

lemma inflation_pos (m : ℕ) : 0 < inflation m := by unfold inflation; positivity

lemma step_low (m : ℕ) (d : 0 < δ) : 16*δ ≤ step m δ := by
  have w : 1 ≤ (3:ℝ)^m := one_le_pow₀ (by norm_num)
  unfold step inflation
  linarith [mul_le_mul_of_nonneg_right w d.le]

def down (n : ℕ) (δ : ℝ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) :=
  if l ∈ erased n k h x then 0 else 8*δ*mark n h l x

def up (n : ℕ) (δ : ℝ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) :=
  if l ∈ erased n k h x then step m δ/2 else 8*δ*mark n h l x

variable (d : 0 < δ) (b : Budget n k B S (step m δ) L)

include d in
lemma bounds (n : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) :
    0 ≤ down n δ h l x ∧ down n δ h l x ≤ up n δ h l x ∧
    up n δ h l x ≤ step m δ/2 := by
  have p := step_low m d
  rw [down,up]
  split
  · exact ⟨le_rfl,by linarith,le_rfl⟩
  have w : (mark n h l x:ℝ) ≤ 3^m := by exact_mod_cast (mark_lt n h l x).le
  refine ⟨by positivity,le_rfl,?_⟩
  unfold step inflation
  linarith [mul_le_mul_of_nonneg_left w d.le]

include b

lemma step_upper : step m δ ≤ 1 := by
  have p := amplitude_pos k B b.scale
  have w : step m δ ≤ amplitude k B (step m δ) :=
    le_mul_of_one_le_right b.scale.le (by exact_mod_cast stride_pos k B)
  exact (w.trans (le_mul_of_one_le_right p.le
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+2))).trans b.span

lemma speed : step m δ * n * (k*S:ℕ) ≤ L := by
  have w : step m δ ≤ 4*amplitude k B (step m δ) := by
    have q : step m δ ≤ amplitude k B (step m δ) :=
      le_mul_of_one_le_right b.scale.le (by exact_mod_cast stride_pos k B)
    linarith [b.scale]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w (by positivity))
    (by positivity)).trans b.speed

include d

theorem band (h : Bank S (k+m)) (l : Fin k) :
    Band L (down n δ h l) (up n δ h l) := by
  have p := b.scale
  have w := speed b
  have z : 0 ≤ L := le_trans (by positivity) w
  refine ⟨z,fun x _ => ?_,fun x _ => ?_,?_⟩
  · obtain ⟨_,v,q⟩ := bounds d n h l x
    linarith [step_upper b]
  · obtain ⟨v,q,_⟩ := bounds d n h l x
    exact v.trans q
  intro x y t v u a g
  obtain ⟨_,r,f⟩ := bounds d n h l x
  obtain ⟨e,j,o⟩ := bounds d n h l y
  have z' := mul_nonneg z a
  rcases lt_or_ge ((k*S:ℕ) * ((n:ℝ)*t)) 1 with q|q
  · by_cases s : l ∈ erased n k h x
    · rw [down,if_pos s]
      linarith
    by_cases c : l ∈ erased n k h y
    · rw [up,if_pos c]
      linarith
    have t' := stage_same v u g s c q
    rw [down,up,if_neg s,if_neg c]
    have same : ternary n h l x = ternary n h l y := by
      funext i
      apply Fin.ext
      change tail n h l x i % 3 = tail n h l y i % 3
      rw [tail,tail,t']
    rw [mark,mark,same]
    exact le_add_of_nonneg_right z'
  linarith [mul_le_mul_of_nonneg_left q p.le,mul_le_mul_of_nonneg_right w a]

def shade (n : ℕ) (δ L : ℝ) (h : Bank S (k+m)) (x : Vec (k+m)) (l : Fin k) :=
  envelope L (down n δ h l) x

lemma shade_range (v : Cube x) (h : Bank S (k+m)) (l : Fin k) :
    0 ≤ shade n δ L h x l ∧ shade n δ L h x l ≤ step m δ/2 :=
  ⟨((band d b h l).range x).1,((band d b h l).select v).2.trans (bounds d n h l x).2.2⟩

lemma shade_safe (v : Cube x) (c : l ∉ erased n k h x) :
    shade n δ L h x l = 8*δ*mark n h l x := by
  have t := (band d b h l).select v
  rwa [down,up,if_neg c,if_neg c,← le_antisymm_iff,eq_comm] at t

end
end Channel.Minimal
