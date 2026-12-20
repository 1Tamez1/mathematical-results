import Channel.FixedRoom
import Channel.WireDecoder

/-! Dimension-only comparison at the same analog map, for every
measurement scale including a sharp equality at no noise and no risk. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

theorem signal_exact (l : 0 ≤ L) (e : 0 ≤ ε) :
    Lists f L ε 0 0 M ↔ Full f L ε 0 M := by
  refine ⟨fun h => ?_,fun h => (h.laws le_rfl).lists⟩
  simpa only [shades,if_true,mul_one] using
    tables_full l e le_rfl h.speed h.pos h.zero_cover

theorem signal_exact_laws (l : 0 ≤ L) (e : 0 ≤ ε) :
    Laws f L ε 0 0 M ↔ Full f L ε 0 M :=
  ⟨fun h => (signal_exact l e).mp h.lists,fun h => h.laws le_rfl⟩

lemma volumeSlots_pos (r : ℕ) (u : 0 < M) (q : 0 ≤ p) (b : p < 1) :
    0 < volumeSlots r M p := by
  have v : 0 < ⌊(M:ℝ)/(1-p)⌋₊ := Nat.le_floor ((le_div_iff₀' (sub_pos.mpr b)).mpr (by
    rw [Nat.cast_one,mul_one]
    exact (sub_le_self _ q).trans (by exact_mod_cast u)))
  unfold volumeSlots
  split <;> positivity

def width (r k M : ℕ) (δ p : ℝ) := volumeSlots r M p * shades k δ

lemma width_bound (r k M : ℕ) (δ : ℝ) (b : p < 1) :
    (1-p)*width r k M δ p ≤ (M:ℝ)*2^(r-1+k) := by
  have v : (shades k δ:ℝ) ≤ 2^k := by
    unfold shades
    split
    · rw [Nat.cast_one]
      exact one_le_pow₀ (by norm_num)
    simp
  rw [width,Nat.cast_mul,pow_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul (volumeSlots_bound r M b) v (by positivity) (by positivity)

theorem Lists.full (a : Lists f L ε δ p M) (l : 0 ≤ L)
    (e : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) (b : p < 1) :
    Full f L ε δ (width r k M δ p) :=
  tables_full l e d a.speed (volumeSlots_pos _ a.pos q b) (a.cover e q b)

theorem Laws.full (a : Laws f L ε δ p M) (l : 0 ≤ L)
    (e : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) (b : p < 1) :
    Full f L ε δ (width r k M δ p) :=
  a.lists.full l e d q b

theorem signal_criterion (l : 0 ≤ L) (e : 0 ≤ ε)
    (s : ∀ x y, dist (f x) (f y) ≤ L*dist x y) (m : 0 < M) :
    Full f L ε 0 M ↔ ∀ y, (tables M (room f 0 y) ε).Nonempty := by
  refine ⟨fun h => (h.laws (le_refl 0)).lists.zero_cover,fun h => ?_⟩
  simpa only [shades,if_true,mul_one] using tables_full l e le_rfl s m h

theorem signal_packing (l : 0 ≤ L) (e : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) (b : p < 1)
    (a : Lists f L ε δ p M) :
    ∃ B, Full f L ε δ B ∧ (1-p)*B ≤ (M:ℝ)*2^(r-1+k) ∧
      (p = 0 → B = M*shades k δ) ∧ (δ = 0 → B = volumeSlots r M p) :=
  ⟨_,a.full l e d q b,width_bound _ _ _ _ b,fun t => by simp [width,volumeSlots,t],
    fun t => by simp [width,shades,t]⟩

end
end Channel.Fixed
