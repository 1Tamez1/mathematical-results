import Channel.NoTagPacking

/-! A finer packing test for one message. Pull an incident pair of
grid points apart, paying the sum of their displacements in Lipschitz
cost. This imposes a second constraint at the next grid size. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory Digital
open scoped Classical
noncomputable section

variable {n m k r : ℕ} {L ε δ T η : ℝ} {C : RealCode r k 1 L} {x y : Vec r}

def down (x : Vec r) (s : ℝ) : Vec r := fun i => max 0 (x i - s)
def up (x : Vec r) (s : ℝ) : Vec r := fun i => min 1 (x i + s)

lemma down_ok (a : Cube x) {s : ℝ} (p : 0 ≤ s) :
    Cube (down x s) ∧ Within s x (down x s) := by
  constructor
  · intro j
    exact ⟨le_max_left _ _,max_le zero_le_one (by linarith [(a j).2])⟩
  intro j
  unfold down
  exact ⟨by linarith [le_max_right (0:ℝ) (x j-s)],
    max_le (by linarith [(a j).1]) (by linarith)⟩

lemma up_ok (a : Cube x) {s : ℝ} (p : 0 ≤ s) :
    Cube (up x s) ∧ Within s x (up x s) := by
  constructor
  · intro j
    exact ⟨le_min zero_le_one (by linarith [(a j).1]),min_le_left _ _⟩
  intro j
  unfold up
  exact ⟨by rw [← min_add_add_right]; exact le_min (by linarith [(a j).2]) (by linarith),
    min_le_right _ _⟩

lemma stretch (a : Cube x) (b : Cube y) (i : Fin r) (w : x i + η ≤ y i)
    (l : η ≤ T) (t : T ≤ 1) :
    ∃ (s u : ℝ), 0 ≤ s ∧ 0 ≤ u ∧ s+u=T-η ∧ down x s i + T ≤ up y u i := by
  let s := min (x i) (T-η)
  have z : 0 ≤ s := le_min (a i).1 (sub_nonneg.mpr l)
  have e : s ≤ T-η := min_le_right _ _
  have g : down x s i = x i - s := max_eq_right (sub_nonneg.mpr (min_le_left _ _))
  refine ⟨s,T-η-s,z,by linarith,by ring,?_⟩
  rw [g,up]
  refine le_min ?_ (by linarith)
  unfold s
  rcases min_choice (x i) (T-η) with v|v <;> rw [v] <;> linarith [(b i).2]

theorem amplify (a : Cube x) (b : Cube y) (i : Fin r) (w : x i + η ≤ y i)
    (l : η ≤ T) (t : T ≤ 1) (g : 2*ε < T) (h : Entire C ε δ)
    {D : ℝ} (z : Within D (C.analog x) (C.analog y)) : 2*δ < D + L*(T-η) := by
  obtain ⟨s,u,ps,pu,e,f⟩ := stretch a b i w l t
  obtain ⟨p,c⟩ := down_ok a ps
  obtain ⟨q,d⟩ := up_ok b pu
  by_contra! r
  have v : Within (2*δ) (C.analog (down x s)) (C.analog (up y u)) := by
    intro j
    have H := C.lip a p ps c j
    have J := C.lip b q pu d j
    rw [← e] at r
    constructor <;> linarith [(z j).1,(z j).2]
  have k := pair (h _ p) (h _ q) (Subsingleton.elim _ _) v i
  linarith [k.2]

lemma meshGap (p : 0 < n) {a b : Digits n r} {i : Fin r} (h : a i < b i) :
    vertex a i + 1/n ≤ vertex b i := by
  have w : (↑(a i).val:ℝ)+1 ≤ (b i).val := by exact_mod_cast h
  rw [vertex,vertex,← add_div]
  exact div_le_div_of_nonneg_right w (by positivity)

theorem displaced (p : 0 < n) (q : 0 < m) (b : m^k < (n+1)^r)
    (l : 1/(n:ℝ) ≤ T) (t : T ≤ 1) (g : 2*ε < T) (h : Entire C ε δ) :
    2*δ < 1/(m:ℝ) + L*(T-1/(n:ℝ)) := by
  obtain ⟨a,c,v,z⟩ := close_pair (fun i : Digits n r => C.analog (vertex i))
    (fun i => C.bounded (vertex_cube _)) q (by simpa [Digits] using b)
  obtain ⟨i,f⟩ := Function.ne_iff.mp v
  rcases lt_or_gt_of_ne f with u|u
  · exact amplify (vertex_cube _) (vertex_cube _) i (meshGap p u) l t g h z
  exact amplify (vertex_cube _) (vertex_cube _) i (meshGap p u) l t g h z.flip

theorem limit (p : 0 < n) (q : 0 < m) (b : m^k < (n+1)^r)
    (l : 1 ≤ L) (t : 2*ε < 1) (g : 1/(n:ℝ) ≤ 2*ε) (h : Entire C ε δ) :
    2*δ ≤ 1/(m:ℝ) + L*(2*ε-1/(n:ℝ)) := by
  let R := 1/(m:ℝ) + L*(2*ε-1/(n:ℝ))
  by_contra! w
  have e : R < 2*δ := w
  have j := zero_lt_one.trans_le l
  let d := (2*δ-R)/(2*L)
  have y : 0 < d := div_pos (by linarith) (by positivity)
  have a : 2*ε < min 1 (2*ε+d) := lt_min t (by linarith)
  have u := displaced p q b (g.trans a.le) (min_le_left _ _) a h
  have f : 2*L*d = 2*δ-R := mul_div_cancel₀ _ (by positivity)
  unfold R at f
  linarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2*ε+d)) j.le]

theorem volume_limit (p : 0 < n) (q : 0 < m) (b : m^k < (n+1)^r)
    (l : 1 ≤ L) (e : 0 < ε) (t : 2*ε < 1) (g : 1/(n:ℝ) ≤ 2*ε)
    (h : Pass C (uniform r) ε δ 0) : 2*δ ≤ 1/(m:ℝ) + L*(2*ε-1/(n:ℝ)) := by
  let R := 1/(m:ℝ) + L*(2*ε-1/(n:ℝ))
  have a : 0 ≤ R := add_nonneg (by positivity) (mul_nonneg (zero_le_one.trans l) (sub_nonneg.mpr g))
  by_contra! w
  have y : R < 2*δ := w
  obtain ⟨A,_,_,_,s⟩ := h.extend_zero l e.le
  have v := limit p q b l t g (s ((R/2+δ)/2) (by linarith) (by linarith))
  change 2*((R/2+δ)/2) ≤ R at v
  linarith

end
end Channel.Packing
