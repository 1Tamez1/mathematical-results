import Proof.Signs
import Proof.Rademacher

/-! A one-line growth inequality for sign determinants.
For any nonsingular sign matrix, a sign column makes the inverse image
large in the sum norm. The final row selects its signs. -/
namespace BD
open Real Matrix Finset
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}

abbrev RealSquare (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma row_expectation (A : RealSquare n) (s : ∀ i j, A i j ^ 2 = 1)
    (u : IsUnit A.det) (hn : 0 < (n:ℝ)) (i : Fin n) :
    9/16 / √(n:ℝ) ≤ 𝔼 w : Fin n → Bool, |A⁻¹ i ⬝ᵥ (spin ∘ w)| := by
  let S := ∑ j, (A⁻¹ i j)^2
  have inv : ∑ j, A⁻¹ i j * A j i = 1 := by
    change (A⁻¹ * A) i i = _
    rw [A.nonsing_inv_mul u,one_apply_eq]
  have cs : 1 ≤ S * (n:ℝ) := by
    have c := sum_mul_sq_le_sq_mul_sq univ (A⁻¹ i) (fun j => A j i)
    simpa [inv,s,S] using c
  have p : 0 < S := pos_of_mul_pos_left (by linarith : 0 < S * (n:ℝ)) hn.le
  have h : 1 ≤ √S * √(n:ℝ) := by
    rw [←sqrt_mul p.le]
    simpa using sqrt_le_sqrt cs
  apply le_trans _ (khintchine (A⁻¹ i) p)
  rw [div_le_iff₀ (sqrt_pos.mpr hn)]
  change 9/16 ≤ 9/16 * √S * √(n:ℝ)
  linarith

lemma large_column (A : RealSquare n) (s : ∀ i j, A i j ^ 2 = 1)
    (u : IsUnit A.det) (hn : 0 < (n:ℝ)) :
    ∃ w : Fin n → Bool, 9/16 * √(n:ℝ) ≤ ∑ i, |A⁻¹ i ⬝ᵥ (spin ∘ w)| := by
  let f := fun w : Fin n → Bool => ∑ i, |A⁻¹ i ⬝ᵥ (spin ∘ w)|
  obtain ⟨w,_,best⟩ := exists_max_image univ f univ_nonempty
  refine ⟨w,le_trans ?_ (expect_le univ_nonempty best)⟩
  unfold f
  rw [expect_sum_comm]
  apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => row_expectation A s u hn i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have p := sqrt_pos.mpr hn
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc (9/16) _ _,mul_self_sqrt hn.le,mul_assoc (n:ℝ),div_mul_cancel₀ _ p.ne']
  exact (mul_comm _ _).le

def signInt (x : ℝ) : ℤ := if 0 ≤ x then 1 else -1

lemma picks_abs (x : ℝ) : (signInt x:ℝ)*x = |x| := by
  unfold signInt
  split
  next h => simp [abs_of_nonneg h]
  next h => simp [abs_of_neg (not_le.mp h)]

lemma int_sign (x : ℝ) : signInt x = 1 ∨ signInt x = -1 := by
  unfold signInt; split <;> simp

lemma schur_gain (A : RealSquare n) (u : IsUnit A.det) (x : Fin n → ℝ) :
    let y := A⁻¹ *ᵥ x
    let B := of fun (i : Fin n) (_ : Unit) => x i
    let C := of fun (_ : Unit) (i : Fin n) => (signInt (y i):ℝ)
    let D := of fun (_ _ : Unit) => (-1:ℝ)
    |(fromBlocks A B C D).det| = |A.det| * (1 + ∑ i, |y i|) := by
  intro y B C D
  letI : Invertible A := A.invertibleOfIsUnitDet u
  have e : (C * (A⁻¹ * B)) () () = ∑ i, |y i| := by
    rw [mul_apply]
    apply sum_congr rfl
    intro i _
    exact picks_abs (y i)
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,Matrix.mul_assoc,det_unique (D - C * (A⁻¹ * B)),
    sub_apply,e,abs_mul]
  change |A.det| * |(-1:ℝ) - (∑ i, |y i|)| = _
  rw [neg_sub_left,abs_neg,add_comm _ 1,abs_of_nonneg (add_nonneg zero_le_one (sum_nonneg fun i _ => abs_nonneg (y i)) : 0 ≤ 1 + ∑ i, |y i|)]

theorem grow_sign {A : Square n} (s : Sign A) (p : A.det ≠ 0) (hn : 0 < n) :
    (A.det.natAbs:ℝ) * (1 + 9/16 * √(n:ℝ)) ≤ signMax (n+1) := by
  let H := A.map (Int.castRingHom ℝ)
  have he : H.det = (A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have u : IsUnit H.det := isUnit_iff_ne_zero.mpr (by rw [he]; exact_mod_cast p)
  have b (i j : Fin n) : H i j ^ 2 = 1 := by
    rcases s i j with h|h <;> simp [H,h]
  obtain ⟨w,hw⟩ := large_column H b u (by exact_mod_cast hn)
  let x := spin ∘ w
  let y := H⁻¹ *ᵥ x
  let B : Matrix (Fin n) Unit ℤ := of fun i _ => if w i then 1 else -1
  let C : Matrix Unit (Fin n) ℤ := of fun _ i => signInt (y i)
  let D : Matrix Unit Unit ℤ := of fun _ _ => -1
  let T := fromBlocks A B C D
  have st : Sign T := by
    rintro (i|i) (j|j)
    · exact s i j
    · simp [T,B]
    · exact int_sign _
    exact Or.inr rfl
  have eq : |(T.det:ℝ)| = |H.det| * (1 + ∑ i, |y i|) := by
    have et : (T.det:ℝ) = (T.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det T
    rw [et]
    unfold T
    rw [fromBlocks_map]
    have eb : B.map (Int.castRingHom ℝ) = of (fun i (_ : Unit) => x i) := by
      ext i j; simp [B,x,spin]
    have ed : D.map (Int.castRingHom ℝ) = of (fun (_ _ : Unit) => (-1:ℝ)) := by
      ext; simp [D]
    rw [eb,ed]
    exact schur_gain H u x
  have t := sign_transport (n:=n+1) st (by simp)
  have bound : |(T.det:ℝ)| ≤ signMax (n+1) := by
    rw [← Int.cast_abs,← Int.cast_natAbs]; exact_mod_cast t
  rw [Int.cast_natAbs,Int.cast_abs,←he]
  rw [eq] at bound
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (abs_nonneg _)) bound

theorem sign_growth (hn : 0 < n) :
    (signMax n:ℝ) * (1 + 9/16 * √(n:ℝ)) ≤ signMax (n+1) := by
  obtain ⟨A,s,m⟩ := sign_maximizer n
  have nz : A.det ≠ 0 := by
    intro h
    have v := signMax_pos hn
    rw [←m,h] at v
    exact (lt_irrefl _ v)
  rw [←m]
  exact grow_sign s nz hn

end
end BD
