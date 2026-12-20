import Channel.EqualAxes

/-! Output bins with all unused width concentrated at the last
join. At exact packing capacity every output must belong to
one bin only, so the final overlap is forbidden. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

def start (b : ℝ) (i : Fin (m+1)) := min ((i.val:ℝ)*b) (1-b)

def Holds (b x : ℝ) (i : Fin (m+1)) := start b i ≤ x ∧ x ≤ start b i+b

def Fits (b : ℝ) (x : Vec k) (v : Digits m k) := ∀ i, Holds b (x i) (v i)

lemma first (p : b ≤ 1) : start b (0 : Fin (m+1)) = 0 := by
  simp [start,sub_nonneg.mpr p]

lemma last (g : 1 ≤ (m+1:ℝ)*b) : start b (Fin.last m) = 1-b := by
  unfold start
  rw [Fin.val_last]
  exact min_eq_right (by linarith)

lemma fits_one (p : 0 < b) (g : 1 ≤ (m+1:ℝ)*b) {z : ℝ} (v : 0 ≤ z ∧ z ≤ 1) :
    ∃ i : Fin (m+1), Holds b z i := by
  let i := min m ⌊z/b⌋₊
  let j : Fin (m+1) := ⟨i,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  have t : (i:ℝ)*b ≤ z := (le_div_iff₀ p).mp
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg v.1 p.le)))
  refine ⟨j,(min_le_left _ _).trans t,?_⟩
  change z ≤ min ((i:ℝ)*b) (1-b)+b
  rw [← min_add_add_right]
  refine le_min ?_ (by linarith [v.2])
  rcases min_choice m ⌊z/b⌋₊ with w|w
  · rw [show i = m from w]
    linarith [v.2]
  have q := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (z/b))
  rw [show i = ⌊z/b⌋₊ from w]
  linarith

lemma fits_cube (p : 0 < b) (g : 1 ≤ (m+1:ℝ)*b) {x : Vec k} (v : Cube x) :
    ∃ u : Digits m k, Fits b x u := by
  choose i s using fun j => fits_one p g (v j)
  exact ⟨i,s⟩

lemma Fits.close {x y : Vec k} {v : Digits m k} (i : Fits b x v) (j : Fits b y v) :
    Within b x y := by
  intro u
  obtain ⟨a,c⟩ := i u
  obtain ⟨g,f⟩ := j u
  constructor <;> linarith

lemma overlap (p : 0 < m) (g : 1 ≤ (m+1:ℝ)*b) (h : (m:ℝ)*b < 1)
    {z : ℝ} (v : 1-b ≤ z) (w : z ≤ m*b) :
    ∃ i : Fin (m+1), i ≠ Fin.last m ∧ Holds b z i ∧ Holds b z (Fin.last m) := by
  let i : Fin (m+1) := ⟨m-1,by omega⟩
  have t : start b i = ((m:ℝ)-1)*b := by
    change min (((m-1:ℕ):ℝ)*b) (1-b) = _
    rw [Nat.cast_sub p,Nat.cast_one,min_eq_left (by linarith : ((m:ℝ)-1)*b ≤ 1-b)]
  refine ⟨i,?_,?_,?_⟩
  · have s : i.val ≠ m := by dsimp [i]; omega
    exact fun r => s (congrArg Fin.val r)
  · rw [Holds,t]
    constructor <;> linarith
  rw [Holds,last g]
  exact ⟨v,by linarith⟩

lemma adjusted {x : Vec k} {v : Digits m k} (w : Fits b x v)
    {i : Fin k} {j : Fin (m+1)} (t : Holds b (x i) j) : Fits b x (Function.update v i j) := by
  intro a
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact t
  rw [Function.update_of_ne e]
  exact w _

end
end Channel.Saturation
