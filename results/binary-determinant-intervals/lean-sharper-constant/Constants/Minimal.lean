import Constants.GridRange
import Constants.ExplicitBanks
import Constants.Fees

/-! A counting lower bound for signed banks and a matching leading
coefficient for upper bounds. The lower bound only concerns a fixed
bank with a single binary selector and a direct bit. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {H J L : ℕ}

theorem Codec.count (h : Codec H L) : 2*H+1 ≤ 2^(L+1) := by
  obtain ⟨Y,f,d,D,x,a,sz,_,_,_,_,_,c⟩ := h
  let val (t : Fin (2*H+1)) := (t.val:ℤ)-H
  choose b bb w wb e using fun t => c (val t) (by rw [abs_le];unfold val;omega)
  let f (t : Fin (2*H+1)) : (Unit ⊕ Y) → Bool :=
    Sum.elim (fun _ => decide (b t = 0)) (fun j => decide (w t j = 0))
  have inj : Function.Injective f := by
    intro i j eq
    have same {u v : ℤ} (h : Bit u) (k : Bit v)
        (e : decide (u=0) = decide (v=0)) : u=v := by
      rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> first | rfl | exact absurd e (by decide)
    have be := same (bb i) (bb j) (congrFun eq (Sum.inl ()))
    have we : w i = w j := funext (fun k => same (wb i k) (wb j k) (congrFun eq (Sum.inr k)))
    have t := e i
    rw [we,be,e] at t
    unfold val at t
    exact Fin.ext (by omega)
  have bound := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_fun,sz,add_comm] using bound

theorem Codec.barrier (h : Codec H L) : H < 2^L := by
  have t := h.count
  rw [pow_succ] at t;omega

lemma exists_codec (H : ℕ) : ∃ k, Codec H k := ⟨_,fee_bank H⟩
def least (H : ℕ) := Nat.find (exists_codec H)
theorem least_ok (H : ℕ) : Codec H (least H) := Nat.find_spec _
theorem least_le (c : Codec H L) : least H ≤ L := Nat.find_min' _ c

theorem least_mono : Monotone least :=
  fun _ j h => least_le ((least_ok j).weaken h)

def digits (H : ℕ) := ⌊log (H:ℝ) / log 2⌋₊+1
def side (k : ℕ) := max 2 ⌈√(k:ℝ)⌉₊
def gridCost (H : ℕ) := digits H+2*side (digits H)+1

theorem digits_spec (p : 0 < H) : H < 2^digits H := by
  have u : (0:ℝ) < H := by positivity
  have g : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [←Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_ofNat,←log_lt_log_iff u (by positivity),log_pow]
  unfold digits;push_cast
  exact (div_lt_iff₀ g).mp (Nat.lt_floor_add_one _)

theorem side_ok (k : ℕ) : k ≤ side k*(side k+1) := by
  have s : √(k:ℝ) ≤ side k := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h := pow_le_pow_left₀ (sqrt_nonneg _) s 2
  rw [sq_sqrt (by positivity)] at h
  have v : k ≤ side k^2 := by exact_mod_cast h
  exact v.trans (by rw [pow_two];gcongr;omega)

theorem grid_ok (p : 0 < H) : Codec H (gridCost H) :=
  Grid.grid_codec (n:=digits H-1) (m:=side (digits H)) (le_max_left _ _)
    (by simpa [digits] using side_ok (digits H)) (by simpa [digits] using digits_spec p)

theorem count_scale (p : 0 < H) : digits H ≤ least H ∧ least H ≤ gridCost H := by
  refine ⟨?_,least_le (grid_ok p)⟩
  have u : (0:ℝ) < H := by positivity
  have g : 0 < log 2 := by linarith [log_two_gt_d9]
  have lt : (H:ℝ) < 2^least H := by exact_mod_cast (least_ok H).barrier
  rw [←log_lt_log_iff u (by positivity),log_pow] at lt
  have t := (Nat.floor_le (div_nonneg (log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast p))
    g.le)).trans_lt ((div_lt_iff₀ g).mpr lt)
  unfold digits;exact Nat.succ_le_of_lt (by exact_mod_cast t)

end
end BD.Optim
