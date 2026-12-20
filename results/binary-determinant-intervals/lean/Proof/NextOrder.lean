import Proof.NearBinary
import Proof.Column

/-! A determinant in a unimodular cofactor position must divide every
integer multiple of the identity factoring through its minor. -/
namespace BD
open Real Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section

variable {n q : ℕ} {D : ℤ}

lemma entry_divisor (w : Entry (n+1) D) :
    ∃ B : Square n, Binary B ∧ B.det.natAbs = D.natAbs ∧
        ∀ (C : Square n) (t : ℤ), C*B = t • 1 → D ∣ t := by
  obtain ⟨U,s,j,b,h,z,_,e⟩ := w
  let B := U.submatrix s.succAbove j.succAbove
  refine ⟨B,fun _ _ => b _ _,?_,?_⟩
  · change (U.updateRow s (Pi.single j 1)).det = _ at e
    rw [← adjugate_apply,adjugate_fin_succ_eq_det_submatrix] at e
    rw [← e]
    simp [Int.natAbs_mul,Int.natAbs_pow,B]
  intro C t eq
  let x := (U⁻¹).col s
  let y (i : Fin n) := x (j.succAbove i)
  let a (i : Fin n) := U (s.succAbove i) j
  have act (i : Fin (n+1)) :
      U i j * D + ∑ k : Fin n, U i (j.succAbove k) * y k = if i=s then 1 else 0 := by
    have e := congrFun (source_column h s) i
    change (∑ l, U i l * x l) = pick s i at e
    rw [Fin.sum_univ_succAbove _ j,show x j = D from z,pick,Pi.single_apply] at e
    exact e
  have eqn : B *ᵥ y = (-D) • a := by
    ext i
    have u := act (s.succAbove i)
    rw [if_neg (Fin.succAbove_ne s i)] at u
    change (∑ k, U (s.succAbove i) (j.succAbove k) * y k) =
        -D * U (s.succAbove i) j
    linarith
  have all : t • y = (-D) • (C *ᵥ a) := by
    rw [←one_mulVec y,←smul_mulVec,←eq,←mulVec_mulVec,eqn,mulVec_smul]
  have div (i : Fin n) : D ∣ t * y i := by
    change D ∣ (t • y) i
    rw [all,Pi.smul_apply,smul_eq_mul,neg_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have f := act s
  rw [if_pos rfl] at f
  have back : D ∣ t * (U s j * D + ∑ k : Fin n, U s (j.succAbove k) * y k) := by
    rw [mul_add,mul_sum]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    apply dvd_sum
    intro k _
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (div k) _
  rwa [f,mul_one] at back

lemma has_complement (B : Square n) (o : OrthRows (toSigns Bᵀ) (n+1)) :
    ∃ C : Square n, C * B = (↑(n+1):ℤ) • 1 := by
  let S := toSigns Bᵀ
  let z : Unit ⊕ Fin n := .inl ()
  let f (i : Fin n) : Unit ⊕ Fin n := .inr i
  let C : Square n := of fun i k => S (f i) (f k) * (-2)
  refine ⟨C,?_⟩
  ext i j
  have u : (C * B) i j = S (f i) ⬝ᵥ (S (f j) - S z) := by
    rw [dotProduct,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique,Pi.sub_apply]
    have a : S (f j) (.inl ()) = S z (.inl ()) := by simp [S,f,z,toSigns]
    rw [a,sub_self,mul_zero,zero_add,mul_apply]
    apply sum_congr rfl
    intro k _
    change (S (f i) (f k) * (-2)) * B k j =
      S (f i) (f k) * ((1-2*B k j) - 1)
    ring
  rw [u,dotProduct_sub,o,o]
  simp [smul_apply,one_apply,f,z]

theorem no_next_order (o : HadamardOrder (n+1)) (e : n+1 = 4*q)
    (p : 2 ≤ q) (size : D.natAbs = M n) : ¬Entry (n+1) D := by
  intro w
  obtain ⟨B,b,v,d⟩ := entry_divisor w
  have ev : 2 ∣ n+1 := ⟨2*q,by omega⟩
  have o' : OrthRows (toSigns Bᵀ) (n+1) :=
    near_binary o ev (fun i j => b j i) (by rw [det_transpose,v,size]; simp)
  obtain ⟨C,h⟩ := has_complement B o'
  have impossible : D.natAbs ∣ n+1 := by
    exact Int.natAbs_dvd_natAbs.mpr (d _ _ h)
  rw [size] at impossible
  exact (design_large o e p).2.not_ge (Nat.le_of_dvd (by omega) impossible)

theorem one_extra_insufficient (o : HadamardOrder (n+1)) (e : n+1 = 4*q) (p : 2 ≤ q) :
    bStar (n+1) + 2 ≤ M n := by
  have z := design_large o e p
  by_contra! h
  have w := realized_iff.mp (star_spec (n:=n+1) (d:=M n-1) (by omega) (by omega))
  obtain ⟨B,b,d,_⟩ := entry_divisor w
  have a : B.det.natAbs = M n - 1 := by simpa using d
  have ev : 2 ∣ n+1 := ⟨2*q,by omega⟩
  have u := forbidden_band o ev b (by omega)
  rw [show M n - B.det.natAbs = 1 by omega,one_mul] at u
  omega

/-- For every power of two starting at 8 the binary order one
less misses its predecessor, and even the next order cannot transfer
the maximum to an inverse. -/
theorem dyadic_obstruction (k : ℕ) :
    let N := 2^(k+3)
    let m := N-1
    ¬DetValue m (M m-1) ∧ ¬Entry N (M m) ∧ bStar N + 2 ≤ M m := by
  let N := 2^(k+3)
  let m := N-1
  let q := 2^(k+1)
  have f : m+1 = N := Nat.sub_add_cancel (show 0 < N by unfold N; positivity)
  have o : HadamardOrder (m+1) := by rw [f]; exact (dyadic (k+3)).hadamard
  have e : m+1 = 4*q := by rw [f]; unfold N q; ring
  have p : 2 ≤ q := by
    unfold q
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  change ¬DetValue m (M m-1) ∧ ¬Entry N (M m) ∧ bStar N + 2 ≤ M m
  rw [←f]
  exact ⟨missing_predecessor o e p,no_next_order o e p rfl,one_extra_insufficient o e p⟩

end
end BD
