import Channel.Ordinal
import Channel.SampleGap

/-! A finite alphabet for each signal coordinate that preserves every
comparison at an integer multiple of 1/D. -/
namespace Channel.Sample
open Presentation.Mesh Finset
noncomputable section

variable {ι : Type} [Fintype ι] {k D z : ℕ}

def values (x : Fin k → Fin (z+1)) : Fin k → ℕ := fun c => (x c).val

lemma gap_nat (x y : Fin k → ℕ) (u : ℕ) :
    gap x y ≤ u ↔ ∀ i, x i ≤ y i+u ∧ y i ≤ x i+u := by
  simp only [gap,Finset.sup_le_iff,mem_univ,forall_true_left,max_le_iff]
  apply forall_congr'
  intro i
  omega

def Agrees (D : ℕ) (f : ι → Vec k)
    (F : ι → Fin k → Fin (Fintype.card ι * D+1)) :=
  ∀ i j (m : ℕ), Within ((m:ℝ)/D) (f i) (f j) ↔
    gap (values (F i)) (values (F j)) ≤ Fintype.card ι * m

theorem discretize (f : ι → Vec k) (p : 0 < D) (b : ∀ i, Cube (f i)) :
    ∃ F, Agrees D f F := by
  let x (c : Fin k) (i : ι) := (D:ℝ) * f i c
  have a (c : Fin k) (i : ι) : 0 ≤ x c i := mul_nonneg (by positivity) (b i c).1
  have l (c : Fin k) (i : ι) : x c i ≤ D :=
    mul_le_of_le_one_right (by positivity) (b i c).2
  let F (i : ι) (c : Fin k) : Fin (Fintype.card ι * D+1) :=
    ⟨ordinal (x c) i,Nat.lt_succ_of_le (ordinal_le (a c) i (l c i))⟩
  have u : 0 < (D:ℝ) := by exact_mod_cast p
  have one (i j : ι) (c : Fin k) (m : ℕ) :
      f i c ≤ f j c + m/(D:ℝ) ↔
        values (F i) c ≤ values (F j) c + Fintype.card ι*m := by
    change _ ↔ ordinal (x c) i ≤ ordinal (x c) j + _
    rw [ordinal_iff (a c),← mul_le_mul_iff_right₀ u,mul_add,mul_div_cancel₀ _ u.ne']
  refine ⟨F,fun i j m => ?_⟩
  rw [gap_nat]
  exact forall_congr' fun c => and_congr (one i j c m) (one j i c m)

lemma from_bound (p : 0 < z) (F : Fin k → Fin (z+1)) : Cube (fromNat z (values F)) := by
  intro i
  have b : values F i ≤ z := Nat.lt_succ_iff.mp (F i).isLt
  exact ⟨by unfold fromNat; positivity,(div_le_one (by positivity : 0 < (z:ℝ))).mpr
    (by exact_mod_cast b)⟩

theorem digits_agree (p : 0 < D) (h : 0 < Fintype.card ι)
    (F : ι → Fin k → Fin (Fintype.card ι * D+1)) :
    Agrees D (fun i => fromNat (Fintype.card ι * D) (values (F i))) F := by
  intro i j m
  rw [gap_within _ _ (by positivity) (by positivity)]
  have w : (m:ℝ)/D*((Fintype.card ι * D:ℕ):ℝ) = ((Fintype.card ι * m:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [w,Nat.cast_le]

end
end Channel.Sample
