import Channel.Receiver
import Channel.LiftAlgorithm
import Channel.Algorithm

/-! Exact rational implementation on the cube, including the final
projection, arbitrary out-of-range readings and all tags. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {r k M P : ℕ} {L ε δ p : ℝ} {D : Machine r k M P ℝ} {A : Machine r k M P ℚ}

open Domain MeasureTheory

def Machine.output {α : Type} [LinearOrder α] [Zero α] [One α]
    (A : Machine r k M P α) (m : Fin M) (y : Fin k → α) (i : Fin r) : α :=
  min 1 (max 0 (A.read m y i))

noncomputable section

def Sound.literal (h : Sound D L ε δ p) (l : 0 ≤ L) (t : Fin P) : Code r k M L :=
  inside (h.code t) (h.legal t) l

lemma Sound.coupled (h : Sound D L ε δ p) (l : 0 ≤ L) : Coupled (h.literal l) :=
  coupled_inside (Joint.of_countable l h.legal) l

lemma Sound.pointwise (h : Sound D L ε δ p) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    Pointwise (h.literal l) (coins P) ε δ p := by
  intro x
  rw [coins_real,div_le_iff₀ (by exact_mod_cast h.pos : (0:ℝ) < P)]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.risk _ x.property)
  intro t b
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  apply Bool.eq_true_of_not_eq_false
  intro w
  exact (inFilter (x:=t) b) (inside_good (h.code t) (h.legal t) l u d
    (h.good t x.val x.property w))

theorem Sound.privateWith (h : Sound D L ε δ p) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    PrivateWith (coins P) r k L ε δ p M :=
  ⟨h.literal l,h.coupled l,fun _ _ => rfl,h.pointwise l u d⟩

lemma Sound.everywhere (h : Sound D L ε δ 0) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    Everywhere r k L ε δ M :=
  ⟨h.literal l ⟨0,h.pos⟩,fun x =>
    inside_good _ _ _ u d (h.entire _ _ x.property)⟩

theorem Refines.literal (f : Refines A D) (b : Sound D L ε δ p) (l : 0 ≤ L)
    (t : Fin P) (x : Fin r → ℚ) (u : UnitPoint x) (m : Fin M) (y : Fin k → ℚ) :
    let a : X r := ⟨over x,unit_over u⟩
    let C := b.literal l t
    over (A.wire t x) = (C.signal a).val ∧ A.tag t x = C.message a ∧
      over (A.output m y) = (C.decoder (m,over y)).val ∧ A.flag t x = D.flag t a.val := by
  refine ⟨f.wire t x,f.tag t x,?_,f.flag t x⟩
  change over (A.output m y) = Query.clip (D.read m (over y))
  rw [← f.read]
  funext i
  simp only [over,Machine.output,Query.clip,Rat.cast_min,Rat.cast_max,Rat.cast_zero,Rat.cast_one]

end

end Channel.Arithmetic
