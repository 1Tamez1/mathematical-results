import Constants.Pivot

/-! Allow a larger real residual while keeping the stochastic threshold. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
variable {A : Matrix X X ℤ} {s j : X} {d : ℤ} {m H : ℕ}

variable {W : ℕ}

lemma real_more (det : A.det = 1) (nz : A⁻¹ j s ≠ 0) (hd : |d| ≤ (W:ℤ)*|A⁻¹ j s|) :
    ∃ α : X → ℝ, α s = d ∧ ∀ y, |∑ i, α i*(bitsAt A y i:ℝ)| ≤ (W:ℝ) := by
  let c : ℝ := d / (A⁻¹ j s:ℝ)
  have non : (A⁻¹ j s:ℝ) ≠ 0 := by exact_mod_cast nz
  have le : |c| ≤ (W:ℝ) := by
    unfold c;rw [abs_div,div_le_iff₀ (abs_pos.mpr non)]
    exact_mod_cast hd
  refine ⟨fun i => c * A⁻¹ j i,div_mul_cancel₀ _ non,?_⟩
  rintro (l|u)
  · have eq : ∑ i, c * (A⁻¹ j i:ℝ) * (bitsAt A (Sum.inl l) i:ℝ) =
        c * (((1:Matrix X X ℤ) j l):ℝ) := by
      rw [←A.nonsing_inv_mul (by rw [det];exact isUnit_one),mul_apply]
      push_cast;rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [eq,one_apply];split <;> simp [le]
  simp [bitsAt,offset]


lemma more_corrected {x y : ℝ} {a : ℤ}
    (hd : |2*((a:ℝ)-y)-x| < 2*(H:ℝ)-1) (b : |y| ≤ (W:ℝ)) :
    |a-round (x/2)| ≤ (H:ℤ)+W-1 := by
  have u := abs_le.mp (abs_sub_round (x/2))
  have v := abs_lt.mp hd
  have t := abs_le.mp b
  have q : |((a-round (x/2):ℤ):ℝ)| < (H:ℝ)+W-1+1 := by
    rw [Int.cast_sub,abs_lt];constructor <;> linarith
  apply Int.le_of_lt_add_one
  exact_mod_cast q


theorem shorten_more (det : A.det = 1) (nz : A⁻¹ j s ≠ 0) (hd : |d| ≤ (W:ℤ)*|A⁻¹ j s|)
    (b : ∀ i, i ≠ s → ∀ j, Bit (A i j)) (size : Fintype.card X ≤ m) (cost : Modest m H) :
    ∃ c : X ⊕ Unit → ℤ, c (Sum.inl s) = d ∧ ∀ y, |translateRow (offset A) c y| ≤ (H:ℤ)+W-1 := by
  obtain ⟨α,fix,small⟩ := real_more det nz hd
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
