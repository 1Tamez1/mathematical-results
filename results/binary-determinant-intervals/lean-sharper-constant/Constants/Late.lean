import Constants.Columns

/-! A final prime that was absent from the old square is detected by
one minor before exposing the other corner. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {T : ℕ} [NeZero T]

def above (T : ℕ) (z : ℤ) := (divisors z).filter fun p => T < p.val

lemma above_card {z : ℤ} (ht : 1 < T) (sz : z.natAbs ≤ T^d) :
    (above T z).card ≤ d := by
  by_cases hn : z.natAbs = 0
  · exact (card_filter_le _ _).trans ((divisors_card _).trans (by simp [hn]))
  let S := (above T z).image Subtype.val
  have sub : S ⊆ z.natAbs.primeFactors := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_subtype.mp (mem_filter.mp hp).1
  have s : S.card = (above T z).card := card_image_of_injective _ Subtype.val_injective
  rw [←s]
  apply (Nat.pow_le_pow_iff_right ht).mp
  calc
    _ = ∏ _i ∈ S, T := by simp
    _ ≤ ∏ i ∈ S, i := by
      apply prod_le_prod'
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hp).2.le
    _ ≤ ∏ i ∈ z.natAbs.primeFactors, i :=
      prod_le_prod_of_subset_of_one_le' sub (fun i hi _ => (Nat.prime_of_mem_primeFactors hi).one_le)
    _ ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := sz

lemma above_matrix (A : Matrix X X ℤ) (ht : 1 < T) (room : Fintype.card X ≤ T)
    (b : ∀ i j, |A i j| ≤ T) : (above T A.det).card ≤ 2*Fintype.card X := by
  apply above_card ht
  apply (det_box A b).trans
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left room _))

variable (A : Matrix X X ℤ) (C : Matrix X Bool ℤ) (x : X → ℤ)

def sampleMinor (i : Bool) (w : Bool → Fin T) :=
  ((BD.start A C).updateRow (Sum.inr i) (corners x w)).det

lemma at_corner (i j : Bool) (w : Bool → Fin T) (a b : Fin T) :
    sampleMinor A C x i (Function.update w j a) - sampleMinor A C x i (Function.update w j b) =
      ((a.val:ℤ)-b.val) * ((BD.start A C).updateRow (Sum.inr i) (pick (Sum.inr j))).det := by
  have eq : corners x (Function.update w j a) =
      ((a.val:ℤ)-b.val) • pick (Sum.inr j) + corners x (Function.update w j b) := by
    rw [← sub_eq_iff_eq_add,corner_change,pick,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [sampleMinor,sampleMinor,eq,det_updateRow_add,det_updateRow_smul,add_sub_cancel_right]

lemma corner_slope (i : Bool) (w : Bool → Fin T) (a b : Fin T) :
    sampleMinor A C x i (Function.update w i a) - sampleMinor A C x i (Function.update w i b) =
      ((a.val:ℤ)-b.val)*A.det := by
  rw [at_corner,← start_bot C _ (bot_right i) (A:=A),updateRow_eq_self,start_det]

lemma corner_fixed (w : Bool → Fin T) (a : Fin T) :
    sampleMinor A C x true (Function.update w false a) = sampleMinor A C x true w := by
  have t := at_corner A C x true false w a (w false)
  rw [Function.update_eq_self,← start_bot C _ (bot_right false) (A:=A),
    det_updateRow_eq_zero (by simp),mul_zero] at t
  exact sub_eq_zero.mp t

lemma corner_retain :
    pr (fun w : Bool → Fin T => |sampleMinor A C x true w| < |A.det|) ≤ 2/(T:ℝ) := by
  rw [pr_resample true]
  apply expect_le univ_nonempty
  intro w _
  let f (a : Fin T) := sampleMinor A C x true (Function.update w true a)
  have bd (a b : Fin T) (ne : a ≠ b) : |A.det| ≤ |f a - f b| := by
    have l : (1:ℤ) ≤ |(a.val:ℤ) - b.val| := by
      have e : a.val ≠ b.val := fun e => ne (Fin.ext e)
      have := abs_pos.mpr (sub_ne_zero.mpr (show (a.val:ℤ) ≠ b.val by exact_mod_cast e))
      omega
    unfold f
    rw [corner_slope,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) l
  let P (a : Fin T) := 0 ≤ f a ∧ f a < |A.det|
  let Q (a : Fin T) := f a < 0 ∧ -f a < |A.det|
  have u : pr P ≤ 1/(T:ℝ) := by
    apply pr_unique
    intro a b ha hb
    by_contra ne
    unfold P at ha hb
    exact (bd a b ne).not_gt (abs_lt.mpr (by omega))
  have v : pr Q ≤ 1/(T:ℝ) := by
    apply pr_unique
    intro a b ha hb
    by_contra ne
    unfold Q at ha hb
    exact (bd a b ne).not_gt (abs_lt.mpr (by omega))
  apply le_trans _ ((pr_or P Q).trans ((add_le_add u v).trans (by exact le_of_eq (by ring))))
  apply pr_mono
  intro a ha
  change |f a| < _ at ha
  unfold P Q
  rw [abs_lt] at ha
  omega

lemma corner_mod (w : Bool → Fin T) (p : Nat.Primes)
    (hp : T < p.val) (hz : (A.det : PF p) ≠ 0) :
    pr (fun a => (sampleMinor A C x false (Function.update w false a) : PF p) = 0) ≤ 1/(T:ℝ) := by
  apply le_trans _ (atom_large hp).le
  apply pr_residue
  intro a b ha hb
  have e := congrArg (fun z : ℤ => (z:PF p)) (corner_slope A C x false w a b)
  simp only [Int.cast_sub,Int.cast_mul,ha,hb,Int.cast_natCast,sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hz)

def newPrime (w : Bool → Fin T) :=
  ∃ p ∈ above T (sampleMinor A C x true w), (A.det : PF p) ≠ 0 ∧
    (sampleMinor A C x false w : PF p) = 0

lemma late_cost (ht : 8*(Fintype.card X+2) ≤ T) (ht' : 40 ≤ T)
    (b : Binary A) (c : ∀ i j, |C i j| ≤ 40) (hx : ∀ i, |x i| ≤ 4) :
    pr (newPrime (T:=T) A C x) ≤ 1/4 := by
  have t : (40:ℤ) ≤ T := by exact_mod_cast ht'
  have one {v : ℤ} (e : Bit v) : |v| ≤ T := (digit_bound e 0).trans (by rw [pow_zero]; omega)
  rw [pr_resample false]
  apply expect_le univ_nonempty
  intro w _
  simp only [newPrime,corner_fixed]
  have span : 4*(above T (sampleMinor A C x true w)).card ≤ T := by
    have l : (above T (sampleMinor A C x true w)).card ≤ 2*Fintype.card (X ⊕ Bool) := by
      apply above_matrix _ (by omega) (by simp;omega)
      intro i j
      rw [updateRow_apply]
      split
      · rcases j with j|j
        · exact (hx j).trans (by omega)
        exact box_entry_bound w _
      rcases i with i|i <;> rcases j with j|j
      · exact one (b _ _)
      · exact (c _ _).trans t
      · exact one zero_bit
      exact one (binary_one _ _)
    simp only [Fintype.card_sum,Fintype.card_bool] at l
    omega
  apply le_trans (b:=(↑(above T (sampleMinor A C x true w)).card:ℝ)*(1/(T:ℝ)))
  · apply pr_index
    intro p hp
    by_cases z : (A.det : PF p) = 0
    · rw [pr_false (fun _ hw => hw.1 z)]; positivity
    exact (pr_mono (fun _ hw => hw.2)).trans (corner_mod _ _ _ _ p (mem_filter.mp hp).2 z)
  have hc : 4*(↑(above T (sampleMinor A C x true w)).card:ℝ) ≤ T := by exact_mod_cast span
  have t0 : (0:ℝ) < T := by positivity
  field_simp; linarith

end
end BD.Optim
