import Presentation.SlotSignal

/-! Only the high part of the tail integer grows with resolution.
The remaining fields count shift bits, coarse residues and erasures. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def highCount (n B s m : ℕ) := (n+1)^m / B^s + 1

abbrev Packet (n B s k m : ℕ) :=
  Fin (highCount n B s m) × (Fin k → Fin 9) ×
    (Fin k → Fin (k+m) → Fin 2) × Finset (Fin k)

def alphabet (n B s k m : ℕ) :=
  highCount n B s m * (9^k * ((2^(k+m))^k * 2^k))

lemma packet_count (n B s k m : ℕ) : Fintype.card (Packet n B s k m) = alphabet n B s k m := by
  simp [Packet,alphabet,Fintype.card_finset]

def packet (n B s : ℕ) (h : Bank S (k+m)) (x : Vector (k+m)) : Packet n B s k m :=
  ⟨⟨tailNumber n k (coarse n x) / B^s % highCount n B s m,Nat.mod_lt _ (Nat.succ_pos _)⟩,
    fun l => ⟨coarse n x (l.castAdd m) % 9,Nat.mod_lt _ (by decide)⟩,
    fun l => change n h l x, erased n k h x⟩

def message (n B s k m : ℕ) (h : Bank S (k+m)) (x : Vector (k+m)) :
    Fin (alphabet n B s k m) :=
  (Fintype.equivFinOfCardEq (packet_count n B s k m)) (packet n B s h x)

variable {x y : Vector (k+m)} {h : Bank S (k+m)}

structure Match (n B s k m : ℕ) (h : Bank S (k+m)) (x y : Vector (k+m)) : Prop where
  high : tailNumber n k (coarse n x) / B^s = tailNumber n k (coarse n y) / B^s
  residue : ∀ l : Fin k, coarse n x (l.castAdd m) % 9 = coarse n y (l.castAdd m) % 9
  bits : ∀ l : Fin k, change n h l x = change n h l y
  losses : erased n k h x = erased n k h y

lemma read_high (n B s k m : ℕ) (h : Bank S (k+m)) {x : Vector (k+m)} (v : Cube x) :
    (packet n B s (k:=k) (m:=m) h x).1.val = tailNumber n k (coarse n x) / B^s :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.div_le_div_right (tail_bound n v).le))

lemma match_of_message (v : Cube x) (w : Cube y)
    (e : message n B s k m h x = message n B s k m h y) : Match n B s k m h x y := by
  have t := (Fintype.equivFinOfCardEq (packet_count n B s k m)).injective e
  have u : packet n B s (k:=k) (m:=m) h x = packet n B s h y := t
  exact ⟨(read_high n B s k m h v).symm.trans (by rw [u,read_high n B s k m h w]),
    fun l => congrArg (fun z => (z.2.1 l).val) u,
    fun l => congrArg (fun z => z.2.2.1 l) u,congrArg (fun z => z.2.2.2) u⟩

end
end Presentation.Mesh
