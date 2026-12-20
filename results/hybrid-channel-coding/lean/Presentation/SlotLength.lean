import Presentation.SlotAverage

/-! The upper bound uses at most (binomial + 1)/p seeds. If no
all-input code of the specified size exists, each individual seed has
mass at most p, even for an arbitrary distribution on the seeds. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {M : ℕ} {p : ℝ} {F : Fin P → RealCode r k M L}

def seedCount (r j : ℕ) (p : ℝ) := ⌈(r.choose j:ℝ) / p⌉₊

lemma seed_upper (v : 0 < p) (e : p ≤ 1) (u : j ≤ r) :
    (seedCount r j p:ℝ) * p ≤ 2 * r.choose j := by
  have t := Nat.ceil_lt_add_one (by positivity : 0 ≤ (r.choose j:ℝ) / p)
  have a := mul_lt_mul_of_pos_right t v
  have b : (1:ℝ) ≤ r.choose j := by exact_mod_cast Nat.choose_pos u
  rw [add_mul,div_mul_cancel₀ _ v.ne',one_mul] at a
  unfold seedCount
  linarith

lemma seed_lower (v : 0 < p) (r j : ℕ) : (r.choose j:ℝ) ≤ p * seedCount r j p :=
  (div_le_iff₀' v).mp (Nat.le_ceil _)

lemma seed_positive (v : 0 < p) (u : j ≤ r) : 0 < seedCount r j p := by
  have t := seed_lower v r j
  have b : (0:ℝ) < r.choose j := by exact_mod_cast Nat.choose_pos u
  exact_mod_cast pos_of_mul_pos_right (b.trans_le t) v.le

theorem Budget.seeded (b : Budget n k B S σ L) (m : ℕ) (u : j ≤ k)
    (d : 0 < δ) (q : 3*δ < σ) (a : 1 ≤ n*ε) (v : 0 < p) (e : p ≤ 1)
    (y : 2 * ((k+m).choose j:ℝ)^2 ≤ p * S^j) :
    ∃ G : Fin (seedCount (k+m) j p) → RealCode (k+m) k (alphabet n B (k-j+1) k m) L,
      Public ε δ p G := by
  apply b.shared m u d q a _ (seed_lower v _ _)
  have g := mul_le_mul_of_nonneg_right (seed_upper v e (u.trans (Nat.le_add_right k m)))
    (Nat.cast_nonneg (α:=ℝ) ((k+m).choose j))
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ v
  exact le_trans (by linarith) y

def Entire (C : RealCode r k M L) (ε δ : ℝ) := ∀ x, Cube x → C.Good ε δ x

theorem seed_atom [Fintype X] {G : X → RealCode r k M L} {w : X → ℝ}
    (a : ∀ i, 0 ≤ w i)
    (c : ∀ x, Cube x → ∑ i ∈ univ.filter (fun i => ¬(G i).Good ε δ x), w i ≤ p)
    {i : X} (b : p < w i) : Entire (G i) ε δ := by
  intro x v
  by_contra q
  exact b.not_ge ((single_le_sum (f:=w) (fun j _ => a j)
    (mem_filter.mpr ⟨mem_univ _,q⟩)).trans (c x v))

end
end Presentation.Mesh
