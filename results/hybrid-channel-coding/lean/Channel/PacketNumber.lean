import Channel.RationalRecovery

/-! Use a mixed radix for the whole packet, including the mask and all
bit matrices. These equivalences support both directions of execution. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S : ℕ} {d e : ℚ} {L : ℝ} {x : Fin (k+m) → ℚ}

def pair {α β : Type} {a b : ℕ} (e : α ≃ Fin a) (f : β ≃ Fin b) :
    α × β ≃ Fin (a*b) := (e.prodCongr f).trans finProdFinEquiv

def block (t : ℕ) {α : Type} {a : ℕ} (e : α ≃ Fin a) :
    (Fin t → α) ≃ Fin (a^t) :=
  ((Equiv.refl (Fin t)).arrowCongr e).trans finFunctionFinEquiv

def mask (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun V i := decide (i ∈ V)
  invFun v := univ.filter (fun i => v i)
  left_inv V := by ext i; simp
  right_inv v := by funext i; simp

def fields (n B s k m : ℕ) : Data n B s k m ≃ Fin (Evaluation.count n B s k m) :=
  let bits := block k finTwoEquiv.symm
  let header := pair (Equiv.refl (Fin (highCount n B s m)))
    (pair (block k (Equiv.refl (Fin 9)))
      (pair (block k (block (k+m) (Equiv.refl (Fin 2)))) ((mask k).trans bits)))
  pair header (block k (block s finTwoEquiv.symm))

def pack (n B s k m : ℕ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) :
    Fin (Evaluation.count n B s k m) :=
  fields n B s k m (packet n B s k m h x)

def unpack (n B s k m : ℕ) (d : ℚ) (a : Fin (Evaluation.count n B s k m)) (y : Fin k → ℚ) :=
  out d ((fields n B s k m).symm a) y

lemma unpack_pack (n B s k m : ℕ) (d : ℚ) (h : Bank S (k+m))
    (x : Fin (k+m) → ℚ) (y : Fin k → ℚ) :
    unpack n B s k m d (pack n B s k m h x) y = out d (packet n B s k m h x) y := by
  rw [pack,unpack,Equiv.symm_apply_apply]

end Channel.Arithmetic
