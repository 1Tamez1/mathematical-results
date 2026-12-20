import Channel.MarkBand

/-! The modified signal determines all head bins to bounded precision.
On common survivors it determines both the original residue and the
ternary mark. The receiver only knows the tag. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory Finset
noncomputable section

variable {n k m S B : ℕ} {l : Fin k} {h : Bank S (k+m)}
  {x y : Vec (k+m)} {δ L t : ℝ}

def signal (n B : ℕ) (δ L : ℝ) (h : Bank S (k+m)) (x : Vec (k+m)) : Vec k :=
  fun l => (transmit n B (step m δ) L h x l + shade n δ L h x l)/2

variable (d : 0 < δ) (b : Budget n k B S (step m δ) L)
include d b

lemma bounded : Cube (signal n B δ L h x) := by
  intro l
  obtain ⟨a,p⟩ := b.signal_range (h:=h) x l
  obtain ⟨q,g⟩ := (band d b h l).range x
  unfold signal shade
  constructor <;> linarith

lemma motion (a : 0 ≤ t) (v : Within t x y) :
    Within (L*t) (signal n B δ L h x) (signal n B δ L h y) := by
  intro l
  obtain ⟨i,j⟩ := b.signal_lip (h:=h) a v l
  have f := (band d b h l).lip a v
  have g := (band d b h l).lip a v.flip
  unfold signal shade
  constructor <;> linarith

variable (v : Cube x) (w : Cube y)
  (z : Similar (4*δ) (signal n B δ L h x) (signal n B δ L h y))
include v w z

lemma drop_mark :
    Similar (step m δ) (transmit n B (step m δ) L h x) (transmit n B (step m δ) L h y) := by
  intro i
  obtain ⟨a,c⟩ := z i
  unfold signal at a c
  obtain ⟨q,f⟩ := shade_range d b v h i
  obtain ⟨r,g⟩ := shade_range d b w h i
  constructor <;> linarith [step_low m d]

lemma read_target (a : l ∉ erased n k h x) (c : l ∉ erased n k h y) :
    mark n h l x = mark n h l y ∧ target n B h l x = target n B h l y := by
  obtain ⟨i,j⟩ := drop_mark d b v w z l
  have e := Nat.le_antisymm (b.near_targets v w a c i) (b.near_targets w v c a j)
  refine ⟨?_,e⟩
  have f := z l
  rw [signal,signal,b.stable v a,b.stable w c,e,shade_safe d b v a,shade_safe d b w c] at f
  rcases lt_trichotomy (mark n h l x) (mark n h l y) with q|q|q
  · have g : (mark n h l x:ℝ)+1 ≤ mark n h l y := by exact_mod_cast q
    linarith [mul_le_mul_of_nonneg_left g d.le,f.2]
  · exact q
  have g : (mark n h l y:ℝ)+1 ≤ mark n h l x := by exact_mod_cast q
  linarith [mul_le_mul_of_nonneg_left g d.le,f.1]

lemma bins {j s M : ℕ} (T : Selector k j s M) (p : 0 < s) (cap : (n+1)^m ≤ B^s)
    (a : ∀ i, coarse n x i < n) (c : ∀ i, coarse n y i < n)
    (u : (busy n k h x).card < j) (u' : (busy n k h y).card < j)
    (tag : T.tag (erased n k h x) = T.tag (erased n k h y)) :
    ∀ i, coarse n x i < coarse n y i + 9 := by
  have g := T.enough _ _ ((few_erasures _ _ _ _).trans_lt u)
    ((few_erasures _ _ _ _).trans_lt u') tag
  have q (x : Vec (k+m)) (a : ∀ i, coarse n x i < n) (l : Fin k) (i : Fin m) :
      tail n h l x i ≤ n :=
    (stage_range n h l x (Fin.natAdd k i)).2.trans (a _)
  obtain ⟨l,e⟩ := match_tail p b.base cap (q x a) (q y c) g (fun l hl =>
    read_target d b v w z (mem_compl.mp (mem_inter.mp hl).1) (mem_compl.mp (mem_inter.mp hl).2))
  intro i
  cases i using Fin.addCases with
  | left i => exact b.near_bins v w (drop_mark d b v w z i).1
  | right i =>
    have f : stage n h l x (Fin.natAdd k i) = stage n h l y (Fin.natAdd k i) :=
      congrFun e i
    have := stage_range n h l x (Fin.natAdd k i)
    have := stage_range n h l y (Fin.natAdd k i)
    omega

end
end Channel.Minimal
