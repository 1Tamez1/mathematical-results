import Constants.Stretched

/-! A small integer row can certify the final scale by its whole determinant. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
variable {A : Matrix X X ℤ} {s j : X} {d : ℤ} {m H : ℕ}

variable {W : ℕ}

lemma powered {r : X → ℤ} (det : A.det = 1) (b : ∀ i, |r i| ≤ 1) :
    ∃ z : X → ℤ, z s = (A.updateRow s r).det ∧ ∀ y, |∑ i, z i * bitsAt A y i| ≤ 1 := by
  let z := r ᵥ* A⁻¹
  have act : z ᵥ* A = r := by
    unfold z;rw [vecMul_vecMul,A.nonsing_inv_mul (by rw [det];exact isUnit_one),vecMul_one]
  refine ⟨z,?_,?_⟩
  · have eq : r = ∑ i, z i • A i := by
      ext j
      rw [←show (z ᵥ* A) j = r j from congrFun act j,Finset.sum_apply]
      rfl
    conv_rhs => rw [eq,det_updateRow_sum,det,smul_eq_mul,mul_one]
  rintro (j|j)
  · change |(z ᵥ* A) j| ≤ 1
    rw [act];exact b _
  simp [bitsAt,offset]

lemma linear_row {z : X → ℤ} (nz : z s ≠ 0) (hd : |d| ≤ (W:ℤ)*|z s|)
    (b : ∀ y, |∑ i, z i*bitsAt A y i| ≤ 1) :
    ∃ α : X → ℝ, α s = d ∧ ∀ y, |∑ i, α i*(bitsAt A y i:ℝ)| ≤ (W:ℝ) := by
  let c : ℝ := d / (z s:ℝ)
  have non : (z s:ℝ) ≠ 0 := by exact_mod_cast nz
  have le : |c| ≤ (W:ℝ) := by
    unfold c;rw [abs_div,div_le_iff₀ (abs_pos.mpr non)]
    exact_mod_cast hd
  refine ⟨fun i => c * z i,div_mul_cancel₀ _ non,?_⟩
  intro y
  have eq : ∑ i, c * (z i:ℝ) * (bitsAt A y i:ℝ) =
      c * (↑(∑ i, z i * bitsAt A y i:ℤ):ℝ) := by
    push_cast;rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [eq,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by exact_mod_cast b y)).trans le

theorem shorten_any {z : X → ℤ} (nz : z s ≠ 0) (hd : |d| ≤ (W:ℤ)*|z s|)
    (dir : ∀ y, |∑ i, z i*bitsAt A y i| ≤ 1)
    (b : ∀ i, i ≠ s → ∀ j, Bit (A i j)) (size : Fintype.card X ≤ m) (cost : Modest m H) :
    ∃ c : X ⊕ Unit → ℤ, c (Sum.inl s) = d ∧ ∀ y, |translateRow (offset A) c y| ≤ (H:ℤ)+W-1 := by
  obtain ⟨α,fix,small⟩ := linear_row nz hd dir
  obtain ⟨pm,ph,cmp⟩ := cost
  have req : (m:ℝ)*log (2*(Fintype.card (X ⊕ Unit):ℝ)) < 2*(2*(H:ℝ)-1)^2 := by
    rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one]
    apply lt_of_le_of_lt _ cmp
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (by positivity)
    gcongr
  have pos : 0 < 2*(H:ℝ)-1 := by linarith [show (1:ℝ) ≤ H by exact_mod_cast ph]
  obtain ⟨w,good⟩ := simultaneous (by positivity) pos α (signedBits A s)
    (sq_out b size) req
  let c (i : X) := if i = s then d else choose (α i) (w i)
  let x := ∑ i, ((c i:ℝ)-α i)
  refine ⟨Sum.elim c (fun _ => -round (x/2)),by simp [c],fun y => ?_⟩
  rw [offset_translate,←sub_eq_add_neg]
  apply more_corrected _ (small y)
  have e : error α (signedBits A s y) w =
      2*((↑(∑ i, c i * bitsAt A y i : ℤ):ℝ)-(∑ i, α i*(bitsAt A y i:ℝ)))-x := by
    unfold x error
    push_cast
    rw [←sum_sub_distrib,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i = s
    · simp [c,h,fix,signedBits]
    simp only [signedBits,if_neg h,c,err]; ring
  rw [←e]
  exact good y

end
end BD.Optim.Discrepancy
