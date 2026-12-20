import Channel.Borel
import Channel.Average
import Presentation.SlotUniversal

/-! A Borel strengthening of the integer-budget construction. Retain the
explicit busy-coordinate certificate through packing and rounding. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n k m r B S j P : ℕ} {σ L δ ε p R : ℝ}

lemma inFilter {α : Type*} {s : Finset α} {p : α → Prop} {d : DecidablePred p}
    {x : α} (h : x ∈ @Finset.filter α p d s) : p x := (mem_filter.mp h).2

theorem packed_shared (b : Budget n k B S σ L) (m : ℕ) (jp : j ≤ k)
    (d : 0 < δ) (q : 3*δ < σ) (a : 1 ≤ n*ε)
    (u : P * (k+m).choose j ≤ S^j) (pos : 0 < P) (g : ((k+m).choose j : ℝ) ≤ p*P) :
    Shared (k+m) k L ε δ p (alphabet n B (k-j+1) k m) P := by
  obtain ⟨V,l,v⟩ := small_family b.banks (jp.trans (Nat.le_add_right k m)) u
  let e : (↑V : Type) ≃ Fin P :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,l])
  let f (i : Fin P) := (e.symm i).val
  refine ⟨pos,fun i => b.code (k-j+1) m δ (f i),
    fun i => {x | j ≤ (busy n k (f i) x).card},
    fun i => legal_budget b _ _ _ _,fun i => busy_borel _ _ _ _,?_,?_⟩
  · intro i x hx good
    exact b.success d q a hx
      ((survivors (lt_of_not_ge good)).resolve_right (not_lt.mpr jp))
  intro x _
  refine le_trans (Nat.cast_le.mpr ?_) g
  have t : Function.Injective f := fun _ _ c => e.symm.injective (Subtype.ext c)
  refine le_trans (card_le_card_of_injOn f ?_ t.injOn) (spread_count v n k x)
  intro i hi
  have t' := inFilter (x:=i) hi
  exact mem_inter.mpr ⟨(e.symm i).property,mem_filter.mpr ⟨mem_univ _,t'⟩⟩

lemma slotted (b : Budget n k B S σ L) (m : ℕ) (u : j ≤ k)
    (d : 0 < δ) (q : 3*δ < σ) (a : 1 ≤ n*ε) (v : 0 < p) (e : p ≤ 1)
    (y : hurdle (k+m) j ≤ p * S^j) :
    Shared (k+m) k L ε δ p (alphabet n B (k-j+1) k m) (seedCount (k+m) j p) := by
  have z := u.trans (Nat.le_add_right k m)
  apply packed_shared b m u d q a _ (seed_positive v z) (seed_lower v _ _)
  have g := mul_le_mul_of_nonneg_right (seed_upper v e z)
    (Nat.cast_nonneg (α:=ℝ) ((k+m).choose j))
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ v
  unfold hurdle at y
  linarith

lemma projected (k m : ℕ) (d : 0 < δ) (a : 1 ≤ n*ε) (z : 0 < n) (c : 1 ≤ L) :
    AllPoints (k+m) k L ε δ (flatCount n k m δ) :=
  ⟨flatCode n k m δ c,legal_flat _ _ _ _ _,flat_success _ _ d a z c⟩

lemma AllPoints.repeat_seeds {M : ℕ} (a : AllPoints r k L ε δ M) (h : 0 < P) (t : 0 ≤ p) :
    Shared r k L ε δ p M P := by
  obtain ⟨C,c,g⟩ := a
  refine ⟨h,fun _ => C,fun _ => ∅,fun _ => c,fun _ => MeasurableSet.empty,
    fun _ x v _ => g x v,fun _ _ => ?_⟩
  simpa using mul_nonneg t (Nat.cast_nonneg (α:=ℝ) P)

/-- Lemma 12 with the literal seed count even when the gain is too
small for the integer base. Each member is Borel and certified. -/
theorem lemma_twelve (m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < n)
    (a : 1 ≤ n*ε) (d : 0 < δ) (c : 1 ≤ L) (y : 0 < p) (e : p ≤ 1)
    (w : 1 ≤ R) (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p) :
    ∃ M : ℕ, Shared (k+m) k L ε δ p M (seedCount (k+m) j p) ∧
      (M:ℝ)*R^(k-j+1) ≤ slackFactor k m j * ((n+1:ℝ)^m + R^(k-j+1)) := by
  let K := hurdle (k+m) j
  let D := rounding k K
  have g : 0 < k := u.trans_le v
  have J := v.trans (Nat.le_add_right k m)
  have r : 1 ≤ K := hurdle_one J
  have b : 1 ≤ D := rounding_one g r
  have l := zero_lt_one.trans_le w
  rcases le_total R D with h|h
  · exact ⟨_,(projected k m d a z c).repeat_seeds (seed_positive y J) y.le,
      flat_bound _ _ _ d w q h⟩
  obtain ⟨S,hS,A,T⟩ := spacing r y u c (by positivity) q t
  obtain ⟨B,hB,f,b'⟩ := floor_base (zero_lt_one.trans_le b) h
  have budget := valid_base g r z hS hB d f q T
  exact ⟨_,slotted budget m v d (by linarith) a y e A,alphabet_bound _ _ _ _ b l b'⟩

theorem certifiedAchievable (m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < n)
    (a : 1 ≤ n*ε) (d : 0 < δ) (c : 1 ≤ L) (y : 0 < p) (e : p ≤ 1)
    (w : 1 ≤ R) (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p) :
    ∃ M P : ℕ, Shared (k+m) k L ε δ p M P ∧ p*P ≤ 2 * (k+m).choose j ∧
      (M:ℝ)*R^(k-j+1) ≤ slackFactor k m j * ((n+1:ℝ)^m + R^(k-j+1)) := by
  obtain ⟨M,h,b⟩ := lemma_twelve m u v z a d c y e w q t
  exact ⟨M,_,h,by rw [mul_comm]; exact seed_upper y e (v.trans (Nat.le_add_right k m)),b⟩

end
end Channel
