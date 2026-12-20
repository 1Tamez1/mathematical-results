import Channel.ReadCarries

/-! One rational evaluation recovers the low word. Division by
powers of n+1 then decodes the trailing bins. No candidate search is needed. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset

variable {n B s k m S : ℕ} {u : Input n k m} {z : Fin k → ℤ} {V : Finset (Fin k)}

def remainder (w : Data n B s k m) (z : Fin k → ℤ) : ℕ :=
  if s = 0 then 0 else
    (predict w.1.2.2.2ᶜ (recoverValue w z) (B:ℚ)).num.toNat

lemma remainder_eq (b : 0 < B) (a : Fits B s z u) (v : s ≤ u.2.2ᶜ.card) :
    remainder (data B s u) z = tail u % B^s := by
  by_cases h : s = 0
  · simp [remainder,h,Nat.mod_one]
  rw [remainder,if_neg h]
  have e := predict_base (Nat.pos_of_ne_zero h) (recoverValue (data B s u) z) v
    (fun l g => recoverValue_eq b a l (mem_compl.mp g))
  change (predict u.2.2ᶜ _ (B:ℚ)).num.toNat = _
  rw [e,Rat.num_natCast,Int.toNat_natCast]

def readTail (w : Data n B s k m) (z : Fin k → ℤ) : ℕ :=
  remainder w z + B^s * w.1.1.val

theorem readTail_eq (b : 0 < B) (a : Fits B s z u) (v : s ≤ u.2.2ᶜ.card) :
    readTail (data B s u) z = tail u := by
  rw [readTail,remainder_eq b a v,high,Nat.mod_add_div]

lemma radix_digit {f : Fin m → ℕ} (a : ∀ i, f i ≤ n) (i : Fin m) :
    digit (n+1) (radix n f) i.val = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      rw [digit,radix,Fin.val_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (a _))]
    | succ i =>
      rw [digit,radix,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by omega : 0 < n+1),
        Nat.div_eq_of_lt (Nat.lt_succ_of_le (a _)),zero_add]
      exact ih (f:=fun i => f i.succ) (fun i => a _) i

def direct (w : Data n B s k m) (z : Fin k → ℤ) : Fin (k+m) → ℕ :=
  let t := readTail w z
  Fin.addCases (headBin w z) (fun i : Fin m => digit (n+1) t i.val)

theorem direct_eq (b : 0 < B) (a : Fits B s z u) (v : s ≤ u.2.2ᶜ.card) :
    direct (data B s u) z = q u := by
  funext i
  simp only [direct,readTail_eq b a v]
  cases i using Fin.addCases with
  | left l => rw [Fin.addCases_left,headBin_eq b a l]
  | right l =>
    rw [Fin.addCases_right]
    exact radix_digit (f:=fun i => q u (Fin.natAdd k i))
      (fun i => Nat.le_of_lt_succ (u.1 _).isLt) l

end Channel.Evaluation
