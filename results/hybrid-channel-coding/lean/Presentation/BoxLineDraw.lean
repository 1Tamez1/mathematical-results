import Presentation.BoxLineCounts

/-! A uniform offset of a nested family of partitions. Only edges
at the chosen residue class can survive a positive-dimensional test. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

variable {p q : Fin (n+1) → Fin (n+1)}

variable {m r s : ℕ} {R : ℕ → ℕ}

structure Scales (R : ℕ → ℕ) (m : ℕ) : Prop where
  start : R 0 = 1
  pos : ∀ i, 0 < R i
  mono : Monotone R
  nest : ∀ i, R i ∣ R (i+1)
  divides : ∀ i, R i ∣ m

def tickets1 (r m : ℕ) : PathCell n → Finset (Fin m)
  | .inl _ => univ
  | .inr j => if n < r then ∅ else univ.filter (fun u : Fin m => r ∣ j.val+1+u.val)

lemma ticket_drops {u : Fin m} {y z : PathCell n} (pr : 0 < r)
    (t : z ∈ active (route (dropTo r u.val)) y) :
    u ∈ tickets1 r m z := by
  rcases z with x|i
  · exact mem_univ _
  rcases y with y|j
  · simp [active_mem,route] at t
  rw [active_mem] at t
  have v := crossed pr (i:=i) (j:=j) (u:=u.val) t
  rw [tickets1,if_neg (not_lt.mpr v.1)]
  exact mem_filter.mpr ⟨mem_univ _,v.2⟩

lemma ticket_early {u : Fin m} {z : PathCell n}
    (a : r ≤ s) (b : r ∣ s) (t : u ∈ tickets1 s m z) : u ∈ tickets1 r m z := by
  rcases z with y|j
  · exact mem_univ _
  rw [tickets1] at t
  split at t
  · simp at t
  rw [tickets1,if_neg (by omega)]
  exact mem_filter.mpr ⟨mem_univ _,dvd_trans b (mem_filter.mp t).2⟩

def oneDraw (n : ℕ) (e : Scales R m) : Draw (line n) R 1 n (Fin m) where
  proj u := along (drops n R u.val)
  sweep u := travel (drops n R u.val)
  mark i := tickets1 (R i) m
  law u := on_line (by unfold drops; rw [e.start,dropTo_id])
  count u := line_rows _ e.mono e.pos _
  basic := by
    intro i u y z t
    exact ticket_drops (e.pos i) t
  after := by
    intro i u y z t
    exact ticket_early (e.mono (Nat.le_succ i)) (e.nest i) (ticket_drops (e.pos _) t)
  lift := by
    rintro i u (y|j) (z|a) t <;> simp [travel,active_mem,arc,tickets1] at *
  rare := by
    rintro i (z|a)
    · simp [tickets1,line]
    rw [tickets1,Fintype.card_fin]
    split
    · simp
    simpa [line] using residue_count (e.pos i) (e.divides i) (a.val+1)
  cutoff := by
    rintro i (z|a) b c
    · simp [line] at c
    simp [tickets1,b]

end
end Presentation.Mesh
