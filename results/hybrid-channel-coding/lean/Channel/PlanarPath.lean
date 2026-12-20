import Channel.PlanarStep

/-! Composition cancels all contributions of internal vertices.
Each sampled path has a potential taking values on the entire plane. -/
namespace Channel.Planar
open Presentation.Mesh Presentation.Antipode
noncomputable section

variable {a b c d u : Pt} {δ : ℝ} {f g h : Pt → Bit} {P Q : ℕ → Pt} {m n : ℕ}

lemma join_left (t : relation a u c d f g) (w : relation u b c d h g) :
    relation a b c d (f+h) g := by
  simp only [relation,Pi.add_apply] at t w ⊢
  linear_combination (norm := (ring_nf; simp [show (2:Bit)=0 from by decide])) t+w

lemma join_right (t : relation a b c u f g) (w : relation a b u d f h) :
    relation a b c d f (g+h) := by
  simp only [relation,Pi.add_apply] at t w ⊢
  linear_combination (norm := (ring_nf; simp [show (2:Bit)=0 from by decide])) t+w

def potential (P : ℕ → Pt) : ℕ → Pt → Bit
  | 0 => 0
  | n+1 => potential P n + ray (P n) (P (n+1))

def Short (δ : ℝ) (P : ℕ → Pt) (n : ℕ) := ∀ i < n, Within δ (P i) (P (i+1))

lemma far (d : 0 ≤ δ) (e : ¬ Within (2*δ) a b) : a ≠ b :=
  fun h => e (h ▸ Within.self _ (by positivity))

lemma segment (z : 0 ≤ δ) (v : Within δ a b) (w : Short δ Q n)
    (e : ∀ i ≤ n, ¬ Within (2*δ) a (Q i))
    (p : ∀ i ≤ n, ¬ Within (2*δ) b (Q i)) :
    relation a b (Q 0) (Q n) (ray a b) (potential Q n) := by
  induction n with
  | zero =>
    simp only [relation,potential,Pi.zero_apply]
    ring_nf
    simp [show (2:Bit)=0 from by decide]
  | succ n ih =>
    rw [potential]
    exact join_right (ih (fun i l => w i (by omega)) (fun i l => e i (by omega))
      (fun i l => p i (by omega))) (step v (w n (Nat.lt_succ_self _)) (e n (by omega))
        (far z (e _ (by omega))) (far z (e _ le_rfl)) (far z (p _ (by omega))) (far z (p _ le_rfl)))

theorem disjoint (z : 0 ≤ δ) (v : Short δ P m) (w : Short δ Q n)
    (e : ∀ i ≤ m, ∀ j ≤ n, ¬ Within (2*δ) (P i) (Q j)) :
    relation (P 0) (P m) (Q 0) (Q n) (potential P m) (potential Q n) := by
  induction m with
  | zero =>
    simp only [relation,potential,Pi.zero_apply]
    ring_nf
    simp [show (2:Bit)=0 from by decide]
  | succ m ih =>
    rw [potential]
    exact join_left (ih (fun i l => v i (by omega)) (fun i l => e i (by omega)))
      (segment z (v m (Nat.lt_succ_self _)) w (e m (by omega)) (e _ le_rfl))

end
end Channel.Planar
