import Channel.PlanarPath

/-! A parity proof of the obstruction for the complete bipartite graph
with three vertices on each side. All statements are finite, and ties
are allowed even inside a path. -/
namespace Channel.Planar
open Presentation.Mesh Presentation.Antipode
noncomputable section

abbrev Row := Fin 3 → Pt → Bit
abbrev Routes := Fin 3 → Fin 3 → ℕ → Pt

variable {a b : Pt} {δ : ℝ} {n : ℕ} {u v : Row} {B : Fin 3 → Pt}

def crossPair (B : Fin 3 → Pt) (f : Row) (i j : Fin 3) : Bit :=
  f i (B j) + f j (B i)

def crossRow (B : Fin 3 → Pt) (f : Row) : Bit :=
  crossPair B f 0 1 + crossPair B f 1 2 + crossPair B f 2 0

def extra (B : Fin 3 → Pt) (a b : Pt) (u v : Row) (i : Fin 3) :=
  u i b + v i a + X a (B i) + X (B i) b

lemma two_paths {i j : Fin 3} (d : B i ≠ B j)
    (h : relation a (B i) b (B j) (u i) (v j))
    (g : relation a (B j) b (B i) (u j) (v i)) :
    crossPair B u i j + crossPair B v i j + extra B a b u v i + extra B a b u v j + 1 = 0 := by
  unfold relation at h g
  rw [oppositeX d] at g
  unfold crossPair extra
  linear_combination (norm := (ring_nf; simp [show (2:Bit)=0 from by decide])) h+g

lemma two_rows (d : Function.Injective B)
    (f : ∀ i j, i ≠ j → relation a (B i) b (B j) (u i) (v j)) :
    crossRow B u + crossRow B v + 1 = 0 := by
  have t (i j : Fin 3) (z : i ≠ j) := two_paths (d.ne z) (f i j z) (f j i (Ne.symm z))
  unfold crossRow
  linear_combination (norm := (ring_nf; simp [show (2:Bit)=0 from by decide]))
    (t 0 1 (by decide))+(t 1 2 (by decide))+(t 2 0 (by decide))

lemma odd_cycle (f : Fin 3 → Bit) (t : ∀ i j, i ≠ j → f i + f j + 1 = 0) : False := by
  apply one_ne_zero (α:=Bit)
  linear_combination (norm := (ring_nf; simp [show (2:Bit)=0 from by decide]))
    (t 0 1 (by decide))+(t 1 2 (by decide))+(t 2 0 (by decide))

theorem crossing (z : 0 ≤ δ) (A B : Fin 3 → Pt) (F : Routes)
    (left : ∀ i j, F i j 0 = A i) (right : ∀ i j, F i j n = B j)
    (small : ∀ i j, Short δ (F i j) n) :
    ∃ i j k l : Fin 3, i ≠ k ∧ j ≠ l ∧
      ∃ s ≤ n, ∃ t ≤ n, Within (2*δ) (F i j s) (F k l t) := by
  by_contra! h
  have d : Function.Injective B := by
    intro i j e
    by_contra g
    apply h 0 i 1 j (by decide) g n le_rfl n le_rfl
    rw [right,right,e]
    exact Within.self _ (by positivity)
  let f (i : Fin 3) : Row := fun j => potential (F i j) n
  apply odd_cycle (fun i => crossRow B (f i))
  intro i k w
  apply two_rows (a:=A i) (b:=A k) d
  intro j l y
  have p := disjoint z (small i j) (small k l) (h i j k l w y)
  rw [left,left,right,right] at p
  exact p

end
end Channel.Planar
