import Channel.ModFamily

/-! A scalar staggered encoder obeys the required modulus at short
distances by its speed, and at long distances by its amplitude. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {m n B S : ℕ} {ω : ℝ → ℝ} {a L t ε δ p σ R K : ℝ} {x y : Vec (1+m)}

lemma long_motion (b : Budget n 1 B S σ L) (bank : Bank S (1+m)) (l : Fin 1)
    (u : Cube x) (v : Cube y) (c : Within t x y) :
    transmit n B σ L bank x l ≤ transmit n B σ L bank y l +
      amplitude 1 B σ * (n*t) + 9 * amplitude 1 B σ := by
  let i := l.castAdd m
  have g : (coarse n x i:ℝ) ≤ (coarse n y i:ℝ) + n*t+1 := by
    unfold coarse
    linarith [bin_start n (u i).1,bin_end n (y i),mul_le_mul_of_nonneg_left
      (c i).1 (Nat.cast_nonneg (α:=ℝ) n)]
  have w := mul_le_mul_of_nonneg_left g (amplitude_pos 1 B b.scale).le
  unfold i at w
  linarith [(b.coarse_range u bank l).2,(b.coarse_range v bank l).1]

lemma signal_side (s : Shape ω) (b : Budget n 1 B S σ (ω a / a)) (bank : Bank S (1+m))
    (pa : 0 < a) (va : a ≤ 1) (g : 2*amplitude 1 B σ*n ≤ 1)
    (q : 18*amplitude 1 B σ ≤ ω a) (l : Fin 1)
    (u : Cube x) (v : Cube y) (pt : 0 ≤ t) (ht : t ≤ 1) (c : Within t x y) :
    transmit n B σ (ω a/a) bank x l ≤ transmit n B σ (ω a/a) bank y l + ω t := by
  rcases le_total t a with h|h
  · exact (b.signal_lip pt c (h:=bank) l).1.trans
      (add_le_add le_rfl (s.early pt h pa va))
  have v₁ := s.mono (show a ∈ Set.Icc (0:ℝ) 1 from ⟨pa.le,va⟩) ⟨pt,ht⟩ h
  have v₂ := s.lower _ ⟨pt,ht⟩
  linarith [long_motion b bank l u v c,mul_le_mul_of_nonneg_right g pt]

lemma signal_control (s : Shape ω) (b : Budget n 1 B S σ (ω a/a))
    (bank : Bank S (1+m)) (pa : 0 < a) (va : a ≤ 1)
    (g : 2*amplitude 1 B σ*n ≤ 1) (q : 18*amplitude 1 B σ ≤ ω a) :
    Controlled ω (transmit n B σ (ω a/a) bank) := by
  intro x y u v i
  have w := (within_dist dist_nonneg).mpr (le_refl (dist x y))
  have t := cube_dist u v
  exact ⟨signal_side s b bank pa va g q i u v dist_nonneg t w,
    signal_side s b bank pa va g q i v u dist_nonneg t w.flip⟩

def same (r : ℕ) (u : Fin S) : Bank S r := fun _ => u

lemma diagonal_count (n : ℕ) (ps : 0 < S) (x : Vec (1+m)) :
    (univ.filter (fun u : Fin S => 1 ≤ (busy n 1 (same (1+m) u) x).card)).card ≤ 1+m := by
  let f (i : Fin (1+m)) : Fin S := ⟨tick n (1*S) (x i) % S,Nat.mod_lt _ ps⟩
  refine (card_le_card (t:=univ.image f) ?_).trans (card_image_le.trans_eq (by simp))
  intro i hi
  obtain ⟨l,w⟩ := card_pos.mp (mem_filter.mp hi).2
  have v : i.val = tick n (1*S) (x l) := by
    simpa [same] using (mem_filter.mp w).2
  exact mem_image.mpr ⟨l,mem_univ _,Fin.ext (by simp only [f,← v,Nat.mod_eq_of_lt i.isLt])⟩

theorem signal_codes (s : Shape ω) (b : Budget n 1 B S (4*δ) (ω a/a))
    (pa : 0 < a) (va : a ≤ 1) (d : 0 < δ) (u : 1 ≤ n*ε)
    (g : 2*amplitude 1 B (4*δ)*n ≤ 1) (q : 18*amplitude 1 B (4*δ) ≤ ω a)
    (budget : (↑(1+m : ℕ) : ℝ) ≤ p*S) :
    Family (1+m) ω ε δ p (alphabet n B 1 1 m) S := by
  let E := fun i : Fin S => {x | 1 ≤ (busy n 1 (same (1+m) i) x).card}
  let bank := same (S:=S) (1+m)
  refine ⟨b.banks,fun i => convert (b.code 1 m δ (bank i)) (legal_budget _ _ _ _ _)
    (signal_control s b (bank i) pa va g q),E,fun _ => busy_borel _ _ _ _,?_,?_⟩
  · intro i x vx cx
    have h : (busy n 1 (bank i) x).card < 1 := lt_of_not_ge cx
    exact b.success d (by linarith) u vx ((survivors h).resolve_right (by omega))
  intro x _
  simpa only [hits,E,Set.mem_setOf] using
    (Nat.cast_le.mpr (diagonal_count n b.banks x)).trans budget

end
end Channel.Modulus
