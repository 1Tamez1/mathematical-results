import Proof.Sieve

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
  let c := 𝔼 v, cost v
  have nc : 0 ≤ c := expect_nonneg fun v _ => hn v
  by_cases z : c = 0
  · obtain ⟨w,hw⟩ := pr_exists (hb.trans_lt (by norm_num))
    have h : cost = 0 := (Fintype.expect_eq_zero_iff_of_nonneg hn).mp z
    refine ⟨w,hw,?_⟩
    change cost w ≤ 16*c
    rw [z,h]; simp
  by_contra! h
  have e : 16*c ≤ 𝔼 w, (cost w + flag (bad w)*(16*c)) := by
    apply le_expect univ_nonempty
    intro w _
    by_cases hw : bad w
    · rw [flag_of _ hw,one_mul]; exact le_add_of_nonneg_left (hn w)
    rw [flag_not _ hw,zero_mul,add_zero]
    exact (h w hw).le
  rw [expect_add_distrib,← expect_mul] at e
  change 16*c ≤ c + pr bad * (16*c) at e
  have t := mul_le_mul_of_nonneg_right hb (show 0 ≤ 16*c by positivity)
  linarith [lt_of_le_of_ne nc (Ne.symm z)]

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

theorem select_vector (V : Spaces X) (d : Nat.Primes → ℕ)
    (dim : ∀ p, finrank (PF p) (V p) + d p ≤ Fintype.card X)
    (ht : 65536 ≤ T) (hr : 2 ≤ r) (scale : (T:ℝ)^r = R^4)
    (S : Finset Nat.Primes) (hs : ∀ p ∈ S, T < p.val)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∃ x : X → ℤ, (∀ i, |x i| ≤ T) ∧ (∀ p : Nat.Primes, p.val ≤ T → ¬miss V d r x p) ∧
      bill V d r S w x ≤ 16 * ((∑ p ∈ S, w p)/R^4) := by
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
  obtain ⟨v,hv,hc⟩ := weighted_choice _ C
    (pr_sieve ht g (fun p _ => chance_miss V d dim p 2 hr))
    (fun v => sum_nonneg fun p _ => mul_nonneg (flag_nn _) (hw p))
  refine ⟨unpack v,box_entry_bound _,fun p hp e => hv ⟨p,hp,e⟩,?_⟩
  exact hc.trans (mul_le_mul_of_nonneg_left he (by norm_num))

end
end BD
