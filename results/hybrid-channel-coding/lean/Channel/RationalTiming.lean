import Channel.PolyOrders

/-! Rational specialization of the time slots. Every decision is made with
exact arithmetic, including floors at negative arguments. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S : ℕ} {d e : ℚ} {L : ℝ} {x : Fin (k+m) → ℚ}

noncomputable section

def over (x : Fin r → ℚ) : Vec r := fun i => x i

end

lemma floor_over (x : ℚ) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.floor_toNat,Rat.floor_cast,Int.floor_toNat]

lemma ceil_over (x : ℚ) : ⌈(x:ℝ)⌉₊ = ⌈x⌉₊ := by
  rw [← Int.ceil_toNat,Rat.ceil_cast,Int.ceil_toNat]

def cell (n : ℕ) (x : ℚ) := ⌊n*x⌋₊

def position (n T : ℕ) (x : ℚ) := T * (n*x - cell n x)

def slot (n T : ℕ) (x : ℚ) := ⌊position n T x⌋₊

lemma cell_over (n : ℕ) (x : ℚ) : bin n x = cell n x := by
  rw [bin,cell,← floor_over, Rat.cast_mul,Rat.cast_natCast]

lemma position_over (n T : ℕ) (x : ℚ) :
    (position n T x:ℝ) = T * (n*(x:ℝ)-bin n x) := by
  rw [position,cell_over]
  push_cast
  rfl

lemma slot_over (n T : ℕ) (x : ℚ) : tick n T x = slot n T x := by
  rw [tick,slot,← floor_over,position_over]

def input (n k m : ℕ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) : Input n k m :=
  (fun i => ⟨cell n (x i) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
   fun l i => if assign (h i) l ≤ slot n (k*S) (x i) then 1 else 0,
   univ.filter (fun l : Fin k => ∃ i, slot n (k*S) (x i) = assign (h i) l))

lemma input_over (n k m : ℕ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) :
    actual n k m h (over x) = input n k m h x := by
  unfold actual change
  simp only [over,input,coarse,extra,erased,slot_over,cell_over]

def packet (n B s k m : ℕ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) : Data n B s k m :=
  data B s (input n k m h x)

lemma packet_over (n B s k m : ℕ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) :
    send n B s k m h (over x) =
    Fintype.equivFinOfCardEq (data_card n B s k m) (packet n B s k m h x) := by
  rw [send,input_over,packet]

end Channel.Arithmetic
