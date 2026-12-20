import Proof.LogBounds
import Proof.Recipe

/-! The budget and the volume of the executable allocation. -/
namespace BD
open Real Filter Presentation.DetRange
noncomputable section

variable {n d r k l e : ℕ}

lemma digits_bound (h : 2 ≤ n) : (digitsNeeded n:ℝ) ≤ 4*log n := by
  have p := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have z := log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) (by exact_mod_cast p :
    (2:ℝ)^(Nat.log 2 n) ≤ n)
  rw [log_pow] at z
  unfold digitsNeeded
  push_cast
  linarith only [z,log_lower h,mul_le_mul_of_nonneg_left log_two_lower
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

theorem capacity_grows : Tendsto capacity atTop atTop := by
  apply tendsto_atTop.2
  intro m
  have small := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [small,eventually_ge_atTop (16*m+6)] with n le big
  have h : 2 ≤ n := by omega
  have pos : 0 ≤ log (n:ℝ) := by linarith [log_lower h]
  simp only [Function.comp_apply,id,Real.norm_eq_abs,abs_of_nonneg pos,Nat.abs_cast] at le
  have aux : 4*digitsNeeded n ≤ n := by
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    linarith [digits_bound h]
  unfold capacity
  omega

structure Allocation (n d r k l e V : ℕ) : Prop where
  main : 2 ≤ d
  lower : 8*(d+r)+3+2*k ≤ n
  upper : n ≤ 8*(d+r)+10+2*k
  digits : (k:ℝ) ≤ 4*log n
  levels : l ≤ k
  rem : r < 2^l
  power : 2^l ≤ 2*(r+1)
  loss : 4*l*r ≤ e + 8*2^l + l*l
  vol : V = d^(4*d-2) * 2^e

theorem split_spec (gt : 2 ≤ d) (le : d ≤ capacity n) (o : HadamardOrder (4*d)) :
    let r := capacity n-d
    let L := d :: chunks (digitsNeeded r) r
    Valid L (digitsNeeded n) ∧ cost L + 3 + 2*digitsNeeded n ≤ n ∧
    L.sum = capacity n ∧ ∃ e : ℕ, Allocation n d r (digitsNeeded n) (digitsNeeded r) e
      (volume L) := by
  let k := digitsNeeded n
  let m := capacity n
  let r := m-d
  let l := digitsNeeded r
  have eq : m = (n-3-2*k)/8 := rfl
  change d ≤ m at le
  have low : 8*m+3+2*k ≤ n := by omega
  have hi : n ≤ 8*m+10+2*k := by omega
  have add : d+r = m := by unfold r; omega
  have hl : l ≤ k := digits_mono (by omega : r ≤ n)
  have p : r < 2^l := digits_gt _
  obtain ⟨v,b,c,e,w,u⟩ := chunks_spec l r p
  have hd : d ≤ 2^k := le_trans (show d ≤ n by omega) (digits_gt n).le
  refine ⟨?_,?_,?_,e,gt,by change 8*(d+r)+3+2*k ≤ n; rwa [add],
    by change n ≤ 8*(d+r)+10+2*k; rwa [add],digits_bound (by omega),hl,p,
    digits_range _,u,?_⟩
  · intro j hj
    change j ∈ d :: chunks l r at hj
    rcases List.mem_cons.mp hj with hdj|hdj
    · subst j
      exact ⟨o,by omega,hd⟩
    obtain ⟨⟨i,rfl⟩,s⟩ := v j hdj
    exact ⟨(dyadic i).block,(dyadic i).pos,s.trans (Nat.pow_le_pow_right (by decide) hl)⟩
  · change 8*d-1 + cost (chunks l r) + 3 + 2*k ≤ n
    omega
  · change d+(chunks l r).sum = m
    rw [b,add]
  change d^(4*d-2) * volume (chunks l r) = _
  rw [w]

theorem recipe_spec (h : 2 ≤ capacity n) :
    Valid (recipe n) (digitsNeeded n) ∧ cost (recipe n) + 3 + 2*digitsNeeded n ≤ n ∧
    (recipe n).sum = capacity n ∧
    ∃ r e : ℕ, mainRadix (capacity n) + r = capacity n ∧
      Allocation n (mainRadix (capacity n)) r (digitsNeeded n) (digitsNeeded r) e
        (volume (recipe n)) := by
  obtain ⟨gen,le,mx⟩ := main_spec (m:=capacity n) (by omega)
  have gt := mx 2 h (by simpa using dyadic 1)
  obtain ⟨v,c,s,e,b⟩ := split_spec gt le gen.block
  exact ⟨v,c,s,_,e,Nat.add_sub_of_le le,b⟩

theorem guaranteed_endpoint (h : 2 ≤ capacity n) : guaranteed n ≤ bStar n :=
  finite_endpoint (recipe n) (recipe_spec h).1 (recipe_spec h).2.1

theorem Allocation.large {V : ℕ} (a : Allocation n d r k l e V) :
    2 ≤ V := by
  rw [a.vol]
  have dp := a.main
  exact le_trans dp ((show d ≤ d^(4*d-2) from
    (pow_one d).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

theorem eventually_achieved :
    ∀ᶠ n : ℕ in atTop, 1 ≤ guaranteed n ∧ guaranteed n ≤ bStar n ∧
      ∀ D ≤ guaranteed n, Entry n D := by
  filter_upwards [capacity_grows.eventually_ge_atTop 2] with n hn
  obtain ⟨v,b,_,_,_,_,a⟩ := recipe_spec hn
  have u := a.large
  refine ⟨by unfold guaranteed; omega,guaranteed_endpoint hn,?_⟩
  intro D hD
  unfold guaranteed at hD
  exact realized_iff.mp (determinant_interval _ v.toOrder b (by omega))

end
end BD
