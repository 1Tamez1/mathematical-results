import Constants.RoundMany
import Mathlib.Algebra.Order.Round

/-! A common all-ones row halves every stochastic width. It costs
only one order and can be used simultaneously in both final rows. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
variable {A : Matrix X X ℤ} {s j : X} {d : ℤ} {m H : ℕ}

def offset (A : Matrix X X ℤ) : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ :=
  fromBlocks A 0 (of (fun _ _ => 1)) 1

def bitsAt (A : Matrix X X ℤ) (y : X ⊕ Unit) (i : X) :=
  offset A (Sum.inl i) y

lemma bit_out (b : ∀ i, i ≠ s → ∀ j, Bit (A i j)) :
    ∀ i, i ≠ Sum.inl s → ∀ j, Bit (offset A i j) := by
  rintro (i|u) h (j|v)
  · exact b i (fun e => h (by rw [e])) j
  · exact zero_bit
  · exact one_bit
  exact binary_one u v

def signedBits (A : Matrix X X ℤ) (s : X) (y : X ⊕ Unit) (i : X) : ℝ :=
  if i = s then 0 else 2*(bitsAt A y i:ℝ)-1

lemma sq_out (b : ∀ i, i ≠ s → ∀ j, Bit (A i j)) (size : Fintype.card X ≤ m)
    (y : X ⊕ Unit) : ∑ i, signedBits A s y i ^ 2 ≤ (m:ℝ) := by
  have cmp (i : X) : signedBits A s y i ^ 2 ≤ 1 := by
    by_cases h : i = s
    · simp [signedBits,h]
    have u : Bit (bitsAt A y i) := bit_out b _ (by simpa) y
    rcases u with e|e <;> norm_num [signedBits,h,e]
  apply (sum_le_sum (s:=univ) (fun i _ => cmp i)).trans
  simpa using size

def Modest (m H : ℕ) :=
  0 < m ∧ 0 < H ∧ (m:ℝ)*log (2*(m+1:ℝ)) < 2*(2*(H:ℝ)-1)^2

lemma real_fit (det : A.det = 1) (nz : A⁻¹ j s ≠ 0) (hd : |d| ≤ |A⁻¹ j s|) :
    ∃ α : X → ℝ, α s = d ∧ ∀ y, |∑ i, α i*(bitsAt A y i:ℝ)| ≤ 1 := by
  let c : ℝ := d / (A⁻¹ j s:ℝ)
  have non : (A⁻¹ j s:ℝ) ≠ 0 := by exact_mod_cast nz
  have le : |c| ≤ 1 := by
    unfold c;rw [abs_div,div_le_one (abs_pos.mpr non)]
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

lemma offset_translate (c : X → ℤ) (k : ℤ) (y : X ⊕ Unit) :
    translateRow (offset A) (Sum.elim c (fun _ => k)) y = (∑ i, c i * bitsAt A y i) + k := by
  have e : offset A (Sum.inr ()) y = 1 := by cases y <;> simp [offset]
  simp [translate_entry,Fintype.sum_sum_type,e,bitsAt]

lemma corrected {x y : ℝ} {a : ℤ}
    (hd : |2*((a:ℝ)-y)-x| < 2*(H:ℝ)-1) (b : |y| ≤ 1) :
    |a-round (x/2)| ≤ (H:ℤ) := by
  have u := abs_le.mp (abs_sub_round (x/2))
  have v := abs_lt.mp hd
  have t := abs_le.mp b
  have q : |((a-round (x/2):ℤ):ℝ)| < (H:ℝ)+1 := by
    rw [Int.cast_sub,abs_lt];constructor <;> linarith
  rw [←Int.cast_natCast,←Int.cast_one,←Int.cast_add,←Int.cast_abs] at q
  exact Int.le_of_lt_add_one (by exact_mod_cast q)


theorem shorten (det : A.det = 1) (nz : A⁻¹ j s ≠ 0) (hd : |d| ≤ |A⁻¹ j s|)
    (b : ∀ i, i ≠ s → ∀ j, Bit (A i j)) (size : Fintype.card X ≤ m) (cost : Modest m H) :
    ∃ c : X ⊕ Unit → ℤ, c (Sum.inl s) = d ∧ ∀ y, |translateRow (offset A) c y| ≤ (H:ℤ) := by
  obtain ⟨α,fix,small⟩ := real_fit det nz hd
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
  apply corrected _ (small y)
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
