import Proof.BitCoin
import Proof.Retry

/-! Independent finite prefixes for all n² entries. The discarded mass is
represented by none. The limiting product law is the model in the paper. -/
namespace BD.Original
open Finset Filter
open scoped Classical BigOperators

abbrev Tape (n l : ℕ) := Fin n → Fin n → Fin l → Bool

def readTable (n l : ℕ) (u : Tape n l) : Option (Flip.Table n) :=
  if ∀ i j, result n l (u i j) ≠ none then
    some (fun i j => (result n l (u i j)).getD false)
  else none

variable {n l : ℕ}

lemma read_iff (u : Tape n l) (w : Flip.Table n) :
    readTable n l u = some w ↔ ∀ i j, result n l (u i j) = some (w i j) := by
  constructor
  · intro yes
    unfold readTable at yes
    split at yes
    next h =>
      have e := Option.some.inj yes
      subst w
      intro i j
      have t := h i j
      cases v : result n l (u i j) with
      | none => exact False.elim (t v)
      | some b => simp [v]
    contradiction
  intro hit
  have ok : ∀ i j, result n l (u i j) ≠ none := fun i j => by rw [hit]; simp
  rw [readTable,if_pos ok]
  congr 1
  funext i j
  rw [hit]
  rfl

theorem read_next (h : cutoff ≤ n) (u : Tape n (l+1)) (w : Flip.Table n)
    (ok : readTable n l (fun i j => Fin.tail (u i j)) = some w) :
    readTable n (l+1) u = some w := by
  rw [read_iff] at ok ⊢
  exact fun i j => persistent h (u i j) (ok i j)

noncomputable section

lemma all_prob {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (P : X → Y → Prop) :
    pr (fun w : X → Y => ∀ i, P i (w i)) = ∏ i, pr (P i) := by
  simp only [pr,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,
    Draw.flag_all,prod_div_distrib,Fintype.prod_sum (fun i y => flag (P i y)),prod_const,card_univ]

def massAt (n l : ℕ) (w : Flip.Table n) :=
  pr (fun t => readTable n l t = some w)

theorem mass_product (w : Flip.Table n) :
    massAt n l w = ∏ i, ∏ j, prefixMass n l (some (w i j)) := by
  unfold massAt
  simp_rw [read_iff]
  rw [all_prob (fun i (u : Fin n → Fin l → Bool) => ∀ j, result n l (u j) = some (w i j))]
  exact prod_congr rfl fun i _ =>
    all_prob (fun j (u : Fin l → Bool) => result n l u = some (w i j))

theorem table_law (h : cutoff ≤ n) (w : Flip.Table n) :
    Tendsto (fun l => massAt n l w) atTop (nhds ((Flip.model (Flip.rate h) n).mass w)) := by
  simp_rw [mass_product]
  change Tendsto _ _ (nhds (∏ i, ∏ j, (Flip.coin (Flip.rate h)).mass (w i j)))
  exact tendsto_finset_prod _ fun i _ =>
    tendsto_finset_prod _ fun j _ => coin_law h (w i j)

def atDepth (n l : ℕ) (f : Flip.Table n → ℝ) :=
  𝔼 u, (readTable n l u).elim 0 f

theorem weighted (f : Flip.Table n → ℝ) :
    atDepth n l f = ∑ w, massAt n l w * f w := by
  have sum (u : Tape n l) : (readTable n l u).elim 0 f =
      ∑ w, flag (readTable n l u = some w) * f w := by
    cases t : readTable n l u with
    | none => simp [flag]
    | some w => simp [flag]
  unfold atDepth
  simp_rw [sum]
  rw [expect_sum_comm]
  simp only [massAt,pr,expect_mul]

theorem all_events (h : cutoff ≤ n) (f : Flip.Table n → ℝ) :
    Tendsto (fun l => atDepth n l f) atTop (nhds ((Flip.model (Flip.rate h) n).E f)) := by
  simp_rw [weighted]
  unfold Law.E
  exact tendsto_finset_sum _ fun w _ => (table_law h w).mul_const _

end
end BD.Original
