import Proof.Sieve
import Proof.Frequency

/-! Simultaneous small-prime avoidance and a bound on the weighted sum
of missed large-prime tests, for a single integer vector. -/
namespace BD
open Finset Matrix Module
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

lemma weighted_choice {Ω : Type} [Fintype Ω] [Nonempty Ω] (bad : Ω → Prop) (cost : Ω → ℝ)
    (hb : pr bad ≤ 7/8) (hn : ∀ w, 0 ≤ cost w) :
    ∃ w, ¬bad w ∧ cost w ≤ 16 * (𝔼 v, cost v) := by
  exact pr_exists_pos (lt_of_lt_of_le (by norm_num) (weighted_frequency bad cost hb hn))

variable {X : Type} [Fintype X] [DecidableEq X] {T : ℕ} [NeZero T]
  {r : ℕ} {R : ℝ}

abbrev Spaces (X : Type) := ∀ p : Nat.Primes, Submodule (PF p) (X → PF p)

def miss (V : Spaces X) (d : Nat.Primes → ℕ) (r : ℕ) (x : X → ℤ) (p : Nat.Primes) :=
  r ≤ d p ∧ vec (PF p) x ∈ V p

def bill (V : Spaces X) (d : Nat.Primes → ℕ) (r : ℕ) (S : Finset Nat.Primes)
    (w : Nat.Primes → ℝ) (x : X → ℤ) :=
  ∑ p ∈ S, flag (miss V d r x p) * w p

lemma chance_miss (V : Spaces X) (d : Nat.Primes → ℕ)
    (dim : ∀ p, finrank (PF p) (V p) + d p ≤ Fintype.card X)
    (p : Nat.Primes) (u : ℕ) (hu : u ≤ r) :
    pr (fun w : X → Fin T => miss V d r (unpack w) p) ≤ (atom T p.val)^u := by
  by_cases e : r ≤ d p
  · apply le_trans _ (box_bound (T:=T) (V p) u
      ((Nat.add_le_add_left (hu.trans e) _).trans (dim p)))
    exact pr_mono fun _ h => h.2
  rw [pr_false (fun _ x => e x.1)]
  exact pow_nonneg (atom_nn _ _) _

theorem select_frequency (V : Spaces X) (d : Nat.Primes → ℕ)
    (dim : ∀ p, finrank (PF p) (V p) + d p ≤ Fintype.card X)
    (ht : 65536 ≤ T) (hr : 2 ≤ r) (scale : (T:ℝ)^r = R^4)
    (S : Finset Nat.Primes) (hs : ∀ p ∈ S, T < p.val)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) :
    1/16 ≤ pr (fun x : X → Fin T =>
      (∀ p : Nat.Primes, p.val ≤ T → ¬miss V d r (unpack x) p) ∧
      bill V d r S w (unpack x) ≤ 16 * ((∑ p ∈ S, w p)/R^4)) := by
  let g (p : Nat.Primes) (v : X → Fin T) := miss V d r (unpack v) p
  let C (v : X → Fin T) := bill V d r S w (unpack v)
  have he : (𝔼 v, C v) ≤ (∑ p ∈ S, w p)/R^4 := by
    unfold C bill
    rw [expect_sum_comm,Finset.sum_div]
    apply sum_le_sum
    intro p hp
    rw [← expect_mul]
    have m := chance_miss (T:=T) V d dim p r le_rfl
    rw [atom_large (hs p hp),div_pow,one_pow,scale] at m
    apply le_trans (mul_le_mul_of_nonneg_right m (hw p))
    exact le_of_eq (by ring)
  have f := weighted_frequency _ C
    (pr_sieve ht g (fun p _ => chance_miss V d dim p 2 hr))
    (fun v => sum_nonneg fun p _ => mul_nonneg (flag_nn _) (hw p))
  apply f.trans
  apply pr_mono
  rintro v ⟨hv,hc⟩
  refine ⟨fun p hp e => hv ⟨p,hp,e⟩,?_⟩
  exact hc.trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem select_vector (V : Spaces X) (d : Nat.Primes → ℕ)
    (dim : ∀ p, finrank (PF p) (V p) + d p ≤ Fintype.card X)
    (ht : 65536 ≤ T) (hr : 2 ≤ r) (scale : (T:ℝ)^r = R^4)
    (S : Finset Nat.Primes) (hs : ∀ p ∈ S, T < p.val)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∃ x : X → ℤ, (∀ i, |x i| ≤ T) ∧ (∀ p : Nat.Primes, p.val ≤ T → ¬miss V d r x p) ∧
      bill V d r S w x ≤ 16 * ((∑ p ∈ S, w p)/R^4) := by
  obtain ⟨v,hv,hc⟩ := pr_exists_pos (lt_of_lt_of_le (by norm_num)
    (select_frequency V d dim ht hr scale S hs w hw))
  exact ⟨unpack v,box_entry_bound _,hv,hc⟩

end
end BD
