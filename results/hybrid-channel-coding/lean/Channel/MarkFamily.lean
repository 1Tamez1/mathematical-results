import Channel.MarkCode

/-! The packed shifts still give the same pointwise guarantee at the
original noise radius, including for a constant tag. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n k m S B M j s P : ℕ} {δ L ε p : ℝ}

theorem certify (T : Selector k j s M) (d : 0 < δ)
    (b : Budget n k B S (step m δ) L) (u : j ≤ k)
    (v : 0 < s) (cap : (n+1)^m ≤ B^s) (a : 10 ≤ (n:ℝ)*ε)
    (g : P * (k+m).choose j ≤ S^j) (pos : 0 < P) (y : ((k+m).choose j:ℝ) ≤ p*P) :
    Shared (k+m) k L ε δ p M P := by
  obtain ⟨V,l,w⟩ := small_family b.banks (u.trans (Nat.le_add_right k m)) g
  let e : (↑V : Type) ≃ Fin P :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,l])
  let f (i : Fin P) := (e.symm i).val
  refine ⟨pos,fun i => device d b T (f i),fun i => bad n k j (f i),
    fun _ => legal _ _ _ _,fun _ => bad_borel _ _ _ _,?_,?_⟩
  · intro i x hx c
    exact success d b T v cap a hx c
  intro x _
  refine le_trans (Nat.cast_le.mpr ?_) y
  have t : Function.Injective f := fun _ _ c => e.symm.injective (Subtype.ext c)
  refine le_trans (card_le_card_of_injOn f ?_ t.injOn) (spread_count w n k (guard n x))
  intro i hi
  have t' := inFilter (x:=i) hi
  exact mem_inter.mpr ⟨(e.symm i).property,mem_filter.mpr ⟨mem_univ _,t'⟩⟩

theorem slotted (T : Selector k j s M) (d : 0 < δ)
    (b : Budget n k B S (step m δ) L) (u : j ≤ k)
    (v : 0 < s) (cap : (n+1)^m ≤ B^s) (a : 10 ≤ (n:ℝ)*ε)
    (z : 0 < p) (e : p ≤ 1) (y : hurdle (k+m) j ≤ p*S^j) :
    Shared (k+m) k L ε δ p M (seedCount (k+m) j p) := by
  have h := u.trans (Nat.le_add_right k m)
  apply certify T d b u v cap a _ (seed_positive z h) (seed_lower z _ _)
  have g := mul_le_mul_of_nonneg_right (seed_upper z e h)
    (Nat.cast_nonneg (α:=ℝ) ((k+m).choose j))
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ z
  unfold hurdle at y
  linarith

end
end Channel.Minimal
