import Channel.ModFamily
import Channel.Prescribed

/-! Reuse a shorter schedule cyclically when the given seed space
has many more points than the reciprocal of the risk. The integer
allowance is respected even when the schedule does not divide P. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {P S d : ℕ} {p : ℝ}

def choice (v : 0 < S) (i : Fin P) : Fin S :=
  ⟨i.val % S,Nat.mod_lt _ v⟩

def turn (S : ℕ) (i : Fin P) : Fin (P/S+1) :=
  ⟨i.val/S,Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

lemma together (v : 0 < S) :
    Function.Injective (fun i : Fin P => (choice v i,turn S i)) := by
  intro i j h
  obtain ⟨g,f⟩ := Prod.mk.inj h
  have q : i.val % S = j.val % S := congrArg Fin.val g
  have u : i.val / S = j.val / S := congrArg Fin.val f
  apply Fin.ext
  exact (Nat.mod_add_div i.val S).symm.trans (by rw [q,u,Nat.mod_add_div])

lemma repeats (P : ℕ) (v : 0 < S) {A : Fin S → Prop} [DecidablePred A] :
    (univ.filter (fun i : Fin P => A (choice v i))).card ≤
    (univ.filter A).card * (P/S+1) := by
  let T := univ.filter A ×ˢ (univ : Finset (Fin (P/S+1)))
  have g : Set.MapsTo (fun i : Fin P => (choice v i,turn S i))
      (↑(univ.filter fun i : Fin P => A (choice v i))) (↑T) := by
    intro i h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,mem_univ _⟩
  apply le_trans (card_le_card_of_injOn _ g (together v).injOn)
  simp [T]

lemma repeats_pay (v : 0 < S) (h : (d:ℝ) ≤ p*P) (u : 2*(d:ℝ) ≤ p*S) :
    (d:ℝ)*((P/S:ℕ)+1:ℝ) ≤ p*P := by
  rcases lt_or_ge P S with q|q
  · simpa [Nat.div_eq_of_lt q]
  have z : ((P/S:ℕ):ℝ)*S ≤ P := by exact_mod_cast Nat.div_mul_le_self P S
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < S by positivity)
  have f : (((P/S:ℕ):ℝ)+1)*S ≤ 2*(P:ℝ) := by
    linarith [show (S:ℝ) ≤ P by exact_mod_cast q]
  linarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) P)]

lemma reuse (v : 0 < S) (h : (d:ℝ) ≤ p*P) (u : 2*(d:ℝ) ≤ p*S)
    (A : Fin S → Prop) [DecidablePred A] (b : (univ.filter A).card ≤ d) :
    ((univ.filter (fun i : Fin P => A (choice v i))).card:ℝ) ≤ p*P := by
  have e := (repeats (A:=A) P v).trans (Nat.mul_le_mul_right _ b)
  refine (Nat.cast_le (α:=ℝ) |>.mpr e).trans ?_
  push_cast
  exact repeats_pay v h u

end
end Channel.Modulus.Seeded
