import Channel.Machine

/-! Both programs use the same seed polynomial, packed message and
rational interpolant. Only floors and ordinary field operations depend
on the source and reading number systems. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

def occupied (n k : ℕ) (h : Bank S r) (x : Fin r → ℚ) :=
  univ.filter (fun i => (h i).val = slot n (k*S) (x i) / k)

lemma occupied_over (n k : ℕ) (h : Bank S r) (x : Fin r → ℚ) :
    occupied n k h x = busy n k h (over x) := by
  ext i
  simp only [occupied,busy,mem_filter,over,slot_over]

def live (n B s k m j P : ℕ) (d : ℚ) :
    Machine (k+m) k (Evaluation.count n B s k m) P ℚ where
  wire t := emit n B s d (route (k+m) j t)
  tag t := pack n B s k m (route (k+m) j t)
  read := unpack n B s k m d
  flag t x := decide (j ≤ (occupied n k (route (k+m) j t) x).card)

noncomputable section

def liveReal (n B s k m j P : ℕ) (δ : ℝ) :
    Machine (k+m) k (Evaluation.count n B s k m) P ℝ where
  wire t := signal n B s (4*δ) (route (k+m) j t)
  tag t x := fields n B s k m (data B s (actual n k m (route (k+m) j t) x))
  read a y i := (direct ((fields n B s k m).symm a) (reading δ y) i:ℝ) / n
  flag t x := decide (j ≤ (busy n k (route (k+m) j t) x).card)

theorem live_refines (n B s k m j P : ℕ) (d : ℚ) :
    Refines (live n B s k m j P d) (liveReal n B s k m j P d) := by
  constructor
  · intro t x
    exact emit_over _ _ _ _ _ _
  · intro t x
    simp only [live,liveReal,pack,packet,input_over]
  · intro a y
    funext i
    simp only [live,liveReal,unpack,out,over,observe_over,Rat.cast_div,Rat.cast_natCast]
  intro t x
  simp only [live,liveReal,occupied_over]

lemma live_tag (n B s k m j P : ℕ) (δ : ℝ) (t : Fin P) :
    Measurable ((liveReal n B s k m j P δ).tag t) := by
  refine from_signature (send_borel n B s k m (route (k+m) j t)) ?_
  intro x y g
  exact congrArg (fields n B s k m)
    ((Fintype.equivFinOfCardEq (data_card n B s k m)).injective g)

lemma live_read (n B s k m j P : ℕ) (δ : ℝ) :
    Measurable (Function.uncurry (liveReal n B s k m j P δ).read) :=
  table_borel δ (fun a z i => (direct ((fields n B s k m).symm a) z i:ℝ) / n)

end

end Channel.Arithmetic
