import Proof.Refresh

/-! Anti-concentration in affine subspaces over arbitrary fields.
Rather than exposing a random subset of coordinates, we integrate out
the last fair bit, enlarge the subspace and use induction. -/
namespace BD
open Finset Module
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

def fade (n m : ℕ) : ℝ := 1 - (m : ℝ)/(2*n)
def blur (n m l t : ℕ) : ℝ :=
  (1/2:ℝ)^l + (fade n m)^t * (1-(1/2:ℝ)^l)

lemma fade_nn {n m : ℕ} (h : m ≤ n) : 0 ≤ fade n m := by
  by_cases hn : n = 0
  · simp [hn,fade]
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)*n),one_mul]
  exact_mod_cast (show m ≤ 2*n by omega)

lemma blur_nn {n m : ℕ} (h : m ≤ n) (l t : ℕ) : 0 ≤ blur n m l t :=
  add_nonneg (by positivity) (mul_nonneg (pow_nonneg (fade_nn h) _)
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))))

variable {X Ω K : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Ω] [Nonempty Ω]
    [Field K] {V : Submodule K (X → K)} {i : X} {m l t : ℕ}

/-- If the quotient sees the chosen coordinate, at most one bit works
and a necessary condition with one more pivot remains. -/
lemma fair_visible (x : X → ℤ) (y : X → K) (hi : axis K i ∉ V) :
    (𝔼 b : Bool, flag (vec K (scrub x i b) + y ∈ V)) ≤
      (1/2:ℝ) * flag (vec K x + y ∈ grow V (axis K i)) := by
  have eq : vec K (scrub x i true) + y = vec K (scrub x i false) + y + axis K i := by
    simp [scrub,add_right_comm]
  have no : vec K (scrub x i true) + y ∈ V → vec K (scrub x i false) + y ∈ V → False := by
    intro ht hf
    rw [eq] at ht
    exact hi ((V.add_mem_iff_right hf).mp ht)
  let W := grow V (axis K i)
  have suff (b : Bool) (hb : vec K (scrub x i b) + y ∈ V) : vec K x + y ∈ W := by
    have hc : vec K (scrub x i false) + y ∈ W := by
      cases b
      · exact le_grow _ _ hb
      rw [eq] at hb
      exact (W.add_mem_iff_left (mem_grow _ _)).mp (le_grow _ _ hb)
    simp only [scrub,Bool.false_eq_true,↓reduceIte,add_zero,vec_sub,vec_single] at hc
    rw [sub_add_eq_add_sub] at hc
    exact (W.sub_mem_iff_left (W.smul_mem _ (mem_grow _ _))).mp hc
  rw [avg_bool]
  by_cases ht : vec K (scrub x i true) + y ∈ V
  · rw [flag_of _ ht,flag_not _ (no ht),flag_of _ (suff _ ht)]; norm_num
  rw [flag_not _ ht,zero_add,div_eq_inv_mul,one_div]
  exact mul_le_mul_of_nonneg_left (flag_mono (suff false)) (by norm_num)

lemma fair_hidden (x : X → ℤ) (y : X → K) (hi : axis K i ∈ V) :
    (𝔼 b : Bool, flag (vec K (scrub x i b) + y ∈ V)) ≤ flag (vec K x + y ∈ V) := by
  apply expect_le univ_nonempty
  intro b _
  apply flag_mono
  have h : vec K (if b then Pi.single i 1 else 0) ∈ V := by
    cases b <;> simp [hi]
  rw [scrub,vec_add,add_right_comm, V.add_mem_iff_left h,vec_sub,vec_single,
      sub_add_eq_add_sub,V.sub_mem_iff_left (V.smul_mem _ hi)]
  exact id

lemma avg_drop (s : Finset X) (F : X → ℝ) (u v : ℝ)
    (low : ∀ i ∈ s, F i ≤ u-v) (high : ∀ i ∉ s, F i ≤ u) :
    (𝔼 i, F i) ≤ u - s.card * v / (Fintype.card X : ℝ) := by
  calc
    _ ≤ 𝔼 i, (u - if i ∈ s then v else 0) := by
      apply expect_le_expect
      intro i _
      split
      · exact low i (by assumption)
      rw [sub_zero]; exact high i (by assumption)
    _ = _ := by
      rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,sum_ite_mem]
      simp

def Diffuse (t : ℕ) (f : Ω → X → ℤ) :=
  ∀ (K : Type) [Field K] (V : Submodule K (X → K)) (y : X → K) (m l : ℕ),
    m ≤ Fintype.card X → Spread V m l →
    pr (fun w => vec K (f w) + y ∈ V) ≤ blur (Fintype.card X) m l t

lemma scrub_bound {f : Ω → X → ℤ} (h : Diffuse t f) (y : X → K)
    (hm : m ≤ Fintype.card X) (hv : Spread V m (l+1)) :
    (𝔼 i : X, 𝔼 w, 𝔼 b : Bool, flag (vec K (scrub (f w) i b) + y ∈ V)) ≤
      blur (Fintype.card X) m (l+1) (t+1) := by
  let n := Fintype.card X
  apply le_trans (avg_drop (outside V) _ (blur n m (l+1) t) (fade n m ^ t / 2) ?_ ?_)
  · have hm' : (m:ℝ) ≤ (outside V).card := by exact_mod_cast hv.now
    have tn := pow_nonneg (fade_nn hm) t
    calc
      _ ≤ blur n m (l+1) t - m * (fade n m ^ t / 2) / (n:ℝ) := by
        exact sub_le_sub_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm' (by positivity)) (by positivity)) _
      _ ≤ _ := by
        change _ ≤ blur n m (l+1) (t+1)
        unfold blur
        rw [pow_succ (fade n m) t]
        have hh : 0 ≤ (1/2:ℝ)^(l+1) * (fade n m)^t * ((m:ℝ)/(2*n)) :=
          mul_nonneg (mul_nonneg (by positivity) tn) (by positivity)
        rw [show (m:ℝ) * (fade n m ^ t / 2) / n =
          fade n m ^ t * ((m:ℝ)/(2*n)) by ring]
        generalize fade n m ^ t = d at hh ⊢
        rw [fade]
        linarith only [hh]
  · intro i hi
    have hr := h K (grow V (axis K i)) y m l hm (hv.grow _)
    unfold pr at hr
    apply le_trans (expect_le_expect fun w _ => fair_visible (f w) y (mem_outside.mp hi))
    rw [← mul_expect]
    apply le_trans (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 1/2))
    unfold n blur
    rw [pow_succ (1/2:ℝ)]
    exact le_of_eq (by ring)
  intro i hi
  have hj : axis K i ∈ V := by simpa using hi
  exact (expect_le_expect fun w _ => fair_hidden (f w) y hj).trans (h K V y m _ hm hv)

lemma Diffuse.next {f : Ω → X → ℤ} (h : Diffuse t f) :
    Diffuse (t+1) (fun u : Toss X × Ω => refresh (f u.2) u.1) := by
  intro K _ V y m l hm hv
  cases l with
  | zero => simpa [blur] using pr_le (fun u : Toss X × Ω => vec K (refresh (f u.2) u.1) + y ∈ V)
  | succ l =>
    rw [pr,avg_prod,avg_prod]
    apply expect_le univ_nonempty
    intro a _
    rw [avg_prod]
    by_cases ha : a = Classical.arbitrary (X × Bool)
    · have eq (z : X → ℤ) : vec K (turn a z) + y ∈ V ↔ vec K z + (-1-y) ∈ V := by
        rw [turn,if_pos ha,vec_sub,vec_one,← V.neg_mem_iff]
        abel_nf
      simp only [refresh,eq]
      apply le_trans _ (scrub_bound h (-1-y) hm hv)
      exact le_of_eq (expect_congr rfl fun _ _ => expect_comm _ _ _)
    simp only [refresh,turn,if_neg ha]
    apply le_trans _ (scrub_bound h y hm hv)
    exact le_of_eq (expect_congr rfl fun _ _ => expect_comm _ _ _)
end
end BD
