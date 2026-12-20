import Constants.RadixCodec

/-! No gaps in the signed sums of any bounded unit triangular circuit. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [LinearOrder X] {H : ℕ} {a t v : ℤ}

lemma step (ok : |v| ≤ 2*a+1) (bound : |t| ≤ a+H*|v|) :
    ∃ b : ℤ, |b| ≤ H ∧ |t-b*v| ≤ a := by
  induction H generalizing t with
  | zero => exact ⟨0,by simp,by simpa using bound⟩
  | succ h ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at bound
    have pos : 0 ≤ (h:ℤ)*|v| := by positivity
    by_cases small : |t| ≤ a
    · exact ⟨0,by rw [abs_zero];positivity,by simpa using small⟩
    obtain ⟨z,hz,sz⟩ : ∃ z : ℤ, |z| ≤ 1 ∧ |t-z*v| ≤ a+h*|v| := by
      have m := abs_le.mp bound
      rw [abs_le] at small
      rcases le_total 0 v with hv|hv
      · rw [abs_of_nonneg hv] at m pos ok ⊢
        by_cases ht : 0 ≤ t
        · exact ⟨1,by norm_num,by rw [one_mul,abs_le];omega⟩
        exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_le];omega⟩
      rw [abs_of_nonpos hv] at m pos ok ⊢
      by_cases ht : 0 ≤ t
      · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_le];omega⟩
      exact ⟨1,by norm_num,by rw [one_mul,abs_le];omega⟩
    obtain ⟨d,hb,hc⟩ := ih sz
    exact ⟨d+z,by rw [Nat.cast_succ];exact (abs_add_le _ _).trans (add_le_add hb hz),
      by rw [show t-(d+z)*v=t-z*v-d*v by ring];exact hc⟩

def after (i : X) := univ.filter (i < ·)

lemma coins (w : X → ℤ)
    (growth : ∀ i, |w i| ≤ 2*(H:ℤ)*(1+∑ j ∈ after i, |w j|))
    (big : |t| ≤ (H:ℤ)*(1+∑ i, |w i|)) :
    ∃ d : X → ℤ, (∀ i, |d i| ≤ H) ∧ |t-w ⬝ᵥ d| ≤ H := by
  suffices claim : ∀ S : Finset X, (∀ i ∈ S, after i ⊆ S) →
      ∀ a : ℤ, |a| ≤ (H:ℤ)*(1+∑ i ∈ S, |w i|) →
      ∃ d : X → ℤ, (∀ i, |d i| ≤ H) ∧ |a-∑ i ∈ S, w i*d i| ≤ H from
    claim _ (fun _ _ => subset_univ _) _ big
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro final a ha
    by_cases ne : S.Nonempty
    · let i := S.min' ne
      have mi : i ∈ S := min'_mem S ne
      let T := S.erase i
      have eq : after i = T := by
        ext j
        simp only [after,T,mem_filter,mem_univ,true_and,mem_erase]
        constructor
        · exact fun h => ⟨h.ne',final i mi (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
        exact fun h => lt_of_le_of_ne (min'_le _ _ h.2) (Ne.symm h.1)
      have good (j) (hj : j ∈ T) : after j ⊆ T := by
        rw [←eq] at hj ⊢
        exact fun l hl => mem_filter.mpr
          ⟨mem_univ _,lt_trans (mem_filter.mp hj).2 (mem_filter.mp hl).2⟩
      let u := (H:ℤ)*(1+∑ j ∈ T, |w j|)
      have sz : |a| ≤ u+H*|w i| := by
        rw [←sum_erase_add S _ mi,←add_assoc,mul_add] at ha
        exact ha
      have l := growth i
      rw [eq,mul_assoc] at l
      obtain ⟨b,hb,hc⟩ := step (by unfold u;linarith : |w i| ≤ 2*u+1) sz
      obtain ⟨d,hd,he⟩ := ih T (erase_ssubset mi) good _ hc
      refine ⟨Function.update d i b,?_,?_⟩
      · intro j;by_cases e : j=i
        · subst j;rw [Function.update_self];exact hb
        rw [Function.update_of_ne e];exact hd j
      rw [←sum_erase_add S _ mi,Function.update_self]
      have f : ∑ j ∈ S.erase i, w j * Function.update d i b j = ∑ j ∈ T, w j*d j :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [f,mul_comm (w i)]
      rw [abs_le] at he ⊢;omega
    rw [not_nonempty_iff_eq_empty.mp ne] at ha ⊢
    exact ⟨0,fun _ => by simp,by simpa using ha⟩

lemma coin_growth {C : Matrix X X ℤ} {p w : X → ℤ}
    (unit : ∀ i, |C i i|=1) (low : ∀ i j, i<j → C i j=0)
    (b : ∀ i j, |C i j| ≤ 2*(H:ℤ)) (s : ∀ i, |p i| ≤ 2*(H:ℤ)) (eq : w ᵥ* C = p)
    (i : X) : |w i| ≤ 2*(H:ℤ)*(1+∑ j ∈ after i, |w j|) := by
  have t : ∑ j ∈ after i, w j*C j i = p i - w i*C i i := by
    have v : ∑ j, w j*C j i = p i := congrFun eq i
    rw [←v,←sum_erase_eq_sub (mem_univ i)]
    apply sum_subset
    · exact fun j hj => mem_erase.mpr ⟨(mem_filter.mp hj).2.ne',mem_univ _⟩
    intro j hj nj
    rw [low j i (lt_of_le_of_ne (le_of_not_gt (fun e => nj (mem_filter.mpr ⟨mem_univ _,e⟩)))
      (mem_erase.mp hj).1),mul_zero]
  have u : |p i-w i*C i i| ≤ (2*(H:ℤ))*(∑ j ∈ after i, |w j|) := by
    rw [←t,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (b _ _) (abs_nonneg _)
  have f := abs_sub (p i) (p i - w i*C i i)
  rw [sub_sub_cancel,abs_mul,unit,mul_one] at f
  rw [mul_add,mul_one]
  exact f.trans (add_le_add (s i) u)


end
end BD.Optim.Cube
