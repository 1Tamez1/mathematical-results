import Channel.PolySignal

/-! The finite packet and its consistency test. The tests use only
integers after a noisy real observation has been rounded down in units
of the positive noise radius. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {B s k t m n S : ℕ} {σ L δ ε p : ℝ} {x y : Vec (k+m)}

abbrev Input (n k m : ℕ) :=
  (Fin (k+m) → Fin (n+1)) × (Fin k → Fin (k+m) → Fin 2) × Finset (Fin k)

abbrev Data (n B s k m : ℕ) :=
  Packet n B s k m × (Fin k → Fin s → Bool)

def count (n B s k m : ℕ) := alphabet n B s k m * (2^s)^k

lemma data_card (n B s k m : ℕ) : Fintype.card (Data n B s k m) = count n B s k m := by
  unfold Data
  rw [Fintype.card_prod,packet_count,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin,count]

def q (u : Input n k m) (i : Fin (k+m)) := (u.1 i).val

def jump (u : Input n k m) (l : Fin k) (i : Fin (k+m)) := (u.2.1 l i).val

def tail (u : Input n k m) := tailNumber n k (q u)
def shiftedTail (u : Input n k m) (l : Fin k) := tailNumber n k (jump u l)

def actual (n k m : ℕ) (h : Bank S (k+m)) (x : Vec (k+m)) : Input n k m :=
  (fun i => ⟨coarse n x i % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
    fun l => change n h l x, erased n k h x)

lemma saved (n : ℕ) (h : Bank S (k+m)) (v : Cube x) :
    q (actual n k m h x) = coarse n x := by
  funext i
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (coarse_bound n v i))

def data (B s : ℕ) (u : Input n k m) : Data n B s k m :=
  ((⟨tail u / B^s % highCount n B s m,Nat.mod_lt _ (Nat.succ_pos _)⟩,
    fun l => ⟨q u (l.castAdd m) % 9,Nat.mod_lt _ (by decide)⟩,u.2),
    fun l => carries B s (tail u) (shiftedTail u l))

def send (n B s k m : ℕ) (h : Bank S (k+m)) (x : Vec (k+m)) :=
  (Fintype.equivFinOfCardEq (data_card n B s k m)) (data B s (actual n k m h x))

lemma send_borel (n B s k m : ℕ) (h : Bank S (k+m)) : Measurable (send n B s k m h) := by
  refine from_signature ((coarse_borel n).prodMk (ticks_borel n (k*S))) ?_
  intro x y he
  have hc : coarse n x = coarse n y := congrArg Prod.fst he
  have ht : ticks n (k*S) x = ticks n (k*S) y := congrArg Prod.snd he
  have ht' (i) : tick n (k*S) (x i) = tick n (k*S) (y i) := congrFun ht i
  have hc' (l : Fin k) : change n h l x = change n h l y := by
    funext i
    simp only [change,extra,ht']
  simp only [send,actual,erased,hc,ht',hc']

def Fits (B s : ℕ) (z : Fin k → ℤ) (u : Input n k m) :=
  ∀ l : Fin k,
    4 * (width k s B:ℤ) * q u (l.castAdd m) ≤ z l + 2 ∧
    z l ≤ 4 * (width k s B:ℤ) * ((q u (l.castAdd m):ℤ)+2) + 1 ∧
    (l ∉ u.2.2 → z l ≤ 4 * (word n B s l (q u+jump u l):ℤ) + 1 ∧
      4 * (word n B s l (q u+jump u l):ℤ) ≤ z l + 2)

instance (B s : ℕ) (z : Fin k → ℤ) (u : Input n k m) : Decidable (Fits B s z u) := by
  unfold Fits
  infer_instance

lemma high (B s : ℕ) (u : Input n k m) :
    (data B s u).1.1.val = tail u / B^s := by
  have g : tail u < (n+1)^m := radix_bound (fun i => Nat.le_of_lt_succ (u.1 _).isLt)
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.div_le_div_right g.le))

lemma fits (n s : ℕ) (b : 0 < B) (d : 0 < δ) (h : Bank S (k+m))
    (v : Cube x) {z : Vec k} (e : Within δ (signal n B s (4*δ) h x) z) :
    Fits B s (reading δ z) (actual n k m h x) := by
  intro l
  obtain ⟨a,c⟩ := signal_band n s b (by positivity : 0 < 4*δ) h x l
  obtain ⟨o,w⟩ := reading_range d z l
  obtain ⟨p,r⟩ := e l
  unfold amp at a c
  rw [saved n h v]
  have low : 4 * (width k s B:ℝ) * coarse n x (l.castAdd m) ≤ (reading δ z l:ℝ)+2 := by
    apply le_of_mul_le_mul_right _ d
    linarith
  have high : (reading δ z l:ℝ) ≤ 4 * (width k s B:ℝ) *
      ((coarse n x (l.castAdd m):ℝ)+2)+1 := by
    apply le_of_mul_le_mul_right _ d
    linarith
  refine ⟨by exact_mod_cast low,by exact_mod_cast high,?_⟩
  intro g
  have y : signal n B s (4*δ) h x l = level n B s (4*δ) l
      (coarse n x + jump (actual n k m h x) l) :=
    Blend.precise n h l x _ v g
  rw [y,level] at p r
  have t : (reading δ z l:ℝ) ≤
      4 * (word n B s l (coarse n x+jump (actual n k m h x) l):ℝ)+1 ∧
      4 * (word n B s l (coarse n x+jump (actual n k m h x) l):ℝ) ≤ (reading δ z l:ℝ)+2 := by
    constructor <;> apply le_of_mul_le_mul_right _ d <;> linarith
  exact_mod_cast t

end
end Channel.Evaluation
