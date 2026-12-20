import Constants.Binet

/-! A sharper comparison of sign determinants across any two orders.
The first block is bounded in mean square and the second by the exact maximum. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

lemma gram (C : Matrix X (Fin k) ℤ) (sg : ∀ i j, C i j = 1 ∨ C i j = -1) :
    (Cᵀ*C).det ≤ (Fintype.card X : ℤ)^k := by
  let G := Cᵀ.map (Int.castRingHom ℝ)
  have e : ((Cᵀ*C).det:ℝ) = (innerMat G).det := by
    change (Int.castRingHom ℝ) (Cᵀ*C).det = _
    rw [RingHom.map_det]
    change ((Cᵀ*C).map (Int.castRingHom ℝ)).det = _
    rw [Matrix.map_mul]
    rfl
  have v (i : Fin k) : G i ⬝ᵥ G i = (Fintype.card X : ℝ) := by
    have u (j : X) : G i j * G i j = 1 := by
      rcases sg j i with a|a <;> simp [G,a]
    simp [dotProduct,u]
  rw [←Int.cast_le (R:=ℝ),e]
  simpa [v] using gram_upper G

def part (A : Matrix X X ℤ) (t : Finset X) (ht : t.card = k) :=
  A.submatrix id (fun j => (take t ht j).val)

lemma single_term (b : Sign A) (hs : s.card = k) (ht : t.card = k)
    (cnt : Fintype.card X = k+m) :
    (chopped A s t).det^2 ≤ volume (part A t ht) s * (signMax m:ℤ)^2 := by
  have ps : Fintype.card X - s.card = m := by omega
  have pt : Fintype.card X - t.card = m := by omega
  let E := A.submatrix (fun i => (rest s ps i).val) (fun j => (rest t pt j).val)
  have h : |E.det| ≤ (signMax m:ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast le_signMax (A:=E) (fun _ _ => b _ _)
  rw [volume_eq _ hs,←sq_abs (chopped _ _ _).det,block _ hs ht ps pt,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (sq_nonneg _)

lemma compare (b : Sign A) (t : Finset X) (ht : t.card = k) (cnt : Fintype.card X = k+m) :
    A.det^2 ≤ ((k+m).choose k : ℤ)*((k:ℤ)+m)^k*(signMax m:ℤ)^2 := by
  let C := part A t ht
  let S := (univ : Finset X).powersetCard k
  let f (s : Finset X) := (chopped A s t).det
  have z : ∑ s ∈ S, f s ^ 2 ≤ ((k:ℤ)+m)^k*(signMax m:ℤ)^2 := by
    calc
      _ ≤ ∑ s ∈ S, volume C s * (signMax m:ℤ)^2 :=
        sum_le_sum fun s h => single_term b (mem_powersetCard.mp h).2 ht cnt
      _ = (Cᵀ*C).det * (signMax m:ℤ)^2 := by rw [←sum_mul,binet]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa [cnt] using gram C (fun _ _ => b _ _)
  have v := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at v
  have eq : S.card = (k+m).choose k := by simp [S,cnt]
  rw [expand A t,ht, mul_assoc]
  apply v.trans
  rw [eq]
  exact mul_le_mul_of_nonneg_left z (by positivity)


theorem sign_compare (k m : ℕ) :
    signMax (k+m)^2 ≤ (k+m).choose k * (k+m)^k * signMax m^2 := by
  obtain ⟨A,b,v⟩ := sign_maximizer (k+m)
  obtain ⟨t,_,e⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin (k+m))).card by simp)
  have p := compare b t e (Fintype.card_fin _)
  rw [←v,←Nat.cast_le (α:=ℤ)]
  push_cast
  rwa [sq_abs]

theorem order_ratio (cnt : k + m = n) :
    (2^k * M n)^2 ≤ (n+1).choose k * (n+1)^k * M m^2 := by
  have p := sign_compare k (m+1)
  rw [←Nat.add_assoc,cnt,sign_binary,sign_binary,←cnt,pow_add,mul_comm (2^k),
    mul_assoc,mul_pow,mul_pow (2^m) (M m),mul_left_comm _ ((2^m)^2)] at p
  subst n
  exact Nat.le_of_mul_le_mul_left p (by positivity)

theorem covered (cnt : k + m = n) (h : M m ≤ bStar n) :
    (2^k * M n)^2 ≤ (n+1).choose k * (n+1)^k * bStar n^2 :=
  (order_ratio cnt).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))


end
end BD.Optim.Minors
