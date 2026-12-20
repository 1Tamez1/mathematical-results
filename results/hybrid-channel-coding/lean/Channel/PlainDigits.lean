import Channel.Machine

/-! A search-free implementation of projection. The tag records a
coarse residue on each analog axis. Round the upper end of the possible
source interval and use that residue to step back to the right bin. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

def liftResidue (T y c : ℕ) := c + T*((y-c)/T)

lemma liftResidue_eq {T q y : ℕ} (a : q ≤ y) (b : y < q+T) :
    liftResidue T y (q%T) = q := by
  have t : 0 < T := by omega
  have h : y-q%T = (y-q)+T*(q/T) := by
    have := Nat.mod_add_div q T
    omega
  rw [liftResidue,h,Nat.add_mul_div_left _ _ t,Nat.div_eq_of_lt (by omega : y-q < T),
    zero_add,Nat.mod_add_div]

def plainSize (n k m u : ℕ) := (u+2)^k * (n+1)^m

def plainFields (n k m u : ℕ) :
    (Fin k → Fin (u+2)) × (Fin m → Fin (n+1)) ≃ Fin (plainSize n k m u) :=
  pair (block k (Equiv.refl _)) (block m (Equiv.refl _))

def plainPack (n k m u : ℕ) (q : Fin (k+m) → ℕ) : Fin (plainSize n k m u) :=
  plainFields n k m u
    (fun l => quant (u+1) (q (l.castAdd m)),fun i => quant n (q (Fin.natAdd k i)))

def plainUnpack (n k m u : ℕ) (a : Fin (plainSize n k m u)) (z : Fin k → ℕ) :
    Fin (k+m) → ℕ :=
  let v := (plainFields n k m u).symm a
  Fin.addCases (fun l => liftResidue (u+2) (z l) (v.1 l).val) (fun i => (v.2 i).val)

lemma plain_inverse {u : ℕ} {q : Fin (k+m) → ℕ} {z : Fin k → ℕ}
    (c : ∀ i, q i ≤ n)
    (h : ∀ l : Fin k, q (l.castAdd m) ≤ z l ∧ z l < q (l.castAdd m)+(u+2)) :
    plainUnpack n k m u (plainPack n k m u q) z = q := by
  funext i
  simp only [plainUnpack,plainPack,Equiv.symm_apply_apply]
  cases i using Fin.addCases with
  | left l =>
    rw [Fin.addCases_left]
    exact liftResidue_eq (h l).1 (h l).2
  | right l =>
    rw [Fin.addCases_right]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (c _))

noncomputable section

def top (n : ℕ) (δ : ℝ) (y : Vec k) := fun i => bin n (y i+δ)

def cycles (n : ℕ) (δ : ℝ) := ⌊4 * δ * n⌋₊

lemma top_spec {x : Vec (k+m)} {y : Vec k} (n : ℕ) (d : 0 < δ) (a : Cube x)
    (h : Within δ (project k m x) y) (l : Fin k) :
    coarse n x (l.castAdd m) ≤ top n δ y l ∧
      top n δ y l < coarse n x (l.castAdd m) + (cycles n δ + 2) := by
  obtain ⟨f,g⟩ := h l
  unfold project at f g
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)),
    bin_difference n ((a _).1.trans f) (by linarith : y l + δ < x (l.castAdd m) + 4*δ)⟩

end

end Channel.Arithmetic
