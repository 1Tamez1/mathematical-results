import Channel.LoadCode

/-! A fixed nonzero timing bank leaves every integer coordinate idle.
The surviving rows give a 1-Lipschitz code on the normalized cube. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n h k r m B : ℕ} {R : ℝ} {a : Box n r} {x : Vec r}

def late (r : ℕ) : Bank 2 r := fun _ => 1

lemma fixed_idle (pn : 0 < n) (p : x ∈ face a) (i : Fin r)
    (u : (line n).dim (axis a i) = 0) (k : ℕ) :
    tick n (k*2) (normalize n x i) = 0 := by
  obtain ⟨le,ge⟩ := in_face.mp p i
  rw [high,u,add_zero] at ge
  have e : x i = low (axis a i) := le_antisymm ge le
  have eq : n * normalize n x i = (low (axis a i) : ℝ) := by
    rw [normalize,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact e
  simp [tick,bin,eq]

lemma busy_bound (pn : 0 < n) (p : x ∈ face a) (k : ℕ) :
    (busy n k (late r) (normalize n x)).card ≤ (grid n r).dim a := by
  rw [busy,card_filter,dimension]
  apply sum_le_sum
  intro i _
  split
  next v =>
    by_contra! h
    rw [fixed_idle pn p i (by omega) k,Nat.zero_div] at v
    contradiction
  exact Nat.zero_le _

lemma slot_safe (pn : 0 < n) (pR : 0 < R)
    (b : Budget n k B 2 (4*(1/R)) 1) (m h : ℕ) :
    Safe n h R (b.code (k-h) m (1/R) (late (k+m))) := by
  rintro x ⟨a,u,v⟩
  have w := normalized (by positivity : 0 < (n:ℝ)) (face_side _ v)
  have d : 0 < 1 / R := by positivity
  apply b.success d (by linarith) (by rw [mul_one_div,div_self (by positivity)]) w
  rw [card_compl,Fintype.card_fin]
  exact Nat.sub_le_sub_left ((few_erasures _ _ _ _).trans ((busy_bound pn v k).trans_eq u)) k

lemma flat_safe (pn : 0 < n) (pR : 0 < R) (k m h : ℕ) :
    Safe n h R (flatCode n k m (1/R) (le_refl 1)) := by
  intro x v
  exact flat_success k m (by positivity : 0 < 1/R)
    (by rw [mul_one_div,div_self (by positivity)]) pn le_rfl _
    (normalized (by positivity) (skeleton_side _ _ _ v))

def gain (n : ℕ) (R : ℝ) := R / (n:ℝ)

lemma unit_gain (pn : 0 < n) (pR : 0 < R) :
    gain n R * n * (1/R) = 1 := by
  rw [gain,div_mul_cancel₀ _ (by positivity),mul_one_div,div_self pR.ne']

lemma good_slots (pn : 0 < n) (pR : 0 < R) (pk : 0 < k)
    (v : 1 ≤ gain n R) (h m : ℕ) :
    ∃ (M : ℕ) (C : RealCode (k+m) k M 1), Safe n h R C ∧
      (M:ℝ) * gain n R ^ (k-h) ≤ overhead k m (k-h) (rounding k 1) *
        (((n:ℝ)+1)^m + gain n R ^ (k-h)) := by
  have d : 0 < 1 / R := by positivity
  have cost := rounding_one pk (le_refl 1)
  have unit := unit_gain pn pR
  rcases le_total (gain n R) (rounding k 1) with g|g
  · exact ⟨_,_,flat_safe pn pR k m h,flat_bound m (k-h) k d v unit.le g⟩
  obtain ⟨B,base,fit,lo⟩ := floor_base (zero_lt_one.trans_le cost) g
  have b : Budget n k B 2 (4*(1/R)) 1 :=
    valid_base pk (le_refl 1) pn (by decide) base d fit unit.le (by rw [unit]; norm_num)
  exact ⟨_,_,slot_safe pn pR b m h,
    alphabet_bound n (k-h) k m cost (zero_lt_one.trans_le v) lo⟩

end
end Channel.Skeleton

