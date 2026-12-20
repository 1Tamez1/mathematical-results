import Constants.Chain

/-! A primitive frame with no support assumption. The two columns
use a square-root size box. One row uses a linear-size box. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

theorem box_columns (size : Fintype.card X ≤ n) (b : Binary A)
    (nz : A.det ≠ 0) (df : deficiency A 1)
    (pt : 1 ≤ T) (ok : Allowed n T 2 99) :
    ∃ C : Matrix X Bool ℤ, (∀ i j, |C i j| ≤ ((T/2:ℕ):ℤ)) ∧
      PrimRows (BD.start A C) (topSet X Bool) := by
  haveI : NeZero T := ⟨by omega⟩
  let S := divisors A.det
  let bad (p) (z : (X → Fin T) × (X → Fin T)) :=
    clash T Aᵀ p z.1 ∧ clash T Aᵀ p z.2
  have pay : pr (fun z => ∃ p ∈ S, bad p z) < 1 := by
    apply lt_of_le_of_lt _ (show ((99:ℕ):ℝ)/100 < 1 by norm_num)
    apply le_trans _ (ok.chance S ((divisor_half b).trans size))
    apply (pr_union S bad (fun _ x => x)).trans
    apply sum_le_sum
    intro p hp
    have d : 1 ≤ defect Aᵀ p := by rw [defect_transpose];exact missing_prime p hp nz
    unfold bad
    rw [pr_both]
    apply pow_le_pow_left₀ (pr_nn _)
    simpa only [pow_one] using clash_bound (T:=T) p d
  obtain ⟨z,good⟩ := pr_exists pay
  let C : Matrix X Bool ℤ := of (fun i j => if j then lineBox z.1 i else lineBox z.2 i)
  refine ⟨C,?_,start_prim _ ?_⟩
  · intro i j
    cases j
    · exact digitAt_bound (z.2 i)
    exact digitAt_bound (z.1 i)
  intro p
  let V := rspace (PF p) Aᵀ
  let W := V ⊔ rspace (PF p) Cᵀ
  by_contra ne
  have top := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (show W ≠ ⊤ from ne))
  rw [finrank_top,finrank_pi] at top
  have sm : finrank (PF p) V ≤ finrank (PF p) W := finrank_mono le_sup_left
  have eq : finrank (PF p) V = (over (PF p) A).rank := col_width _ _
  have low := df p
  unfold defect at low
  have dv : p ∈ S :=
    (mem_divisors nz).mpr (defect_positive.mp (by unfold defect;omega))
  have sub : W ≤ V := (Submodule.eq_of_le_of_finrank_le
    (show V ≤ W from le_sup_left) (by omega)).symm.le
  have sub' : rspace (PF p) Cᵀ ≤ V := le_sup_right.trans sub
  exact good ⟨p,dv,sub' (row_in _ Cᵀ true),sub' (row_in _ Cᵀ false)⟩

lemma mixed_sieve (ht : 512 ≤ T) {S : Finset Nat.Primes} (s : S.card ≤ 2*T) :
    ∑ p ∈ S, atom T p.val ^ 2 ≤ 0.53 := by
  haveI : NeZero T := ⟨by omega⟩
  have t : (512:ℝ) ≤ T := by exact_mod_cast ht
  have t0 : (0:ℝ) < T := by linarith
  have e : (∑ p ∈ S, invp p) ≤ (T:ℝ)/50 := by
    have g : 8192 ≤ 16*T := by omega
    simpa only [Nat.cast_mul,Nat.cast_ofNat,show (16:ℝ)=16 by rfl] using
      (harmonic_small g (S:=S) (by omega)).trans (by push_cast;linarith : (↑(16*T:ℕ):ℝ)/800 ≤ T/50)
  have u (p : Nat.Primes) :
      atom T p.val ^ 2 ≤ invp p^2 + 2/(T:ℝ)*invp p + (1/(T:ℝ))^2 := by
    apply (pow_le_pow_left₀ (atom_nn _ _) (atom_le T p) 2).trans
    unfold invp; exact le_of_eq (by ring)
  apply (sum_le_sum (s:=S) (fun p _ => u p)).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have v : (S.card:ℝ) ≤ 2*T := by exact_mod_cast s
  apply (add_le_add (add_le_add (prime_squares S)
    (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2/(T:ℝ))))
    (mul_le_mul_of_nonneg_right v (sq_nonneg (1/(T:ℝ))))).trans
  field_simp;linarith

variable {i j : X} {s : Finset X}

lemma once_more (hj : A j = pick j) (ne : i ≠ j) (h : ∀ i j, |A i j| ≤ T)
    (ht : 512 ≤ T) (room : 5*Fintype.card X ≤ T) :
    pr (lateFailure (T:=T) A i j) ≤ 0.4 := by
  haveI : NeZero T := ⟨by omega⟩
  rw [pr_resample j]
  apply expect_le univ_nonempty
  intro w _
  let S := above T (minorAt A i w)
  have card : S.card ≤ 2*Fintype.card X := by
    apply above_matrix _ (by omega) (by omega)
    intro k l;rw [updateRow_apply]
    split
    · exact box_entry_bound w _
    exact h _ _
  let f (p : Nat.Primes) (a : Fin T) :=
    (A.det : PF p) ≠ 0 ∧ (minorAt A j (Function.update w j a) : PF p) = 0
  apply le_trans (b:=(S.card:ℝ)*(1/(T:ℝ)))
  · apply pr_union_le S f
    · rintro a ⟨p,hp,l,hz,z⟩
      rw [minor_fixed hj ne] at hp
      exact ⟨p,mem_filter.mpr ⟨hp,l⟩,hz,z⟩
    intro p hp
    by_cases z : (A.det : PF p) = 0
    · rw [pr_false (fun _ hw => hw.1 z)]; positivity
    exact (pr_mono (fun _ hw => hw.2)).trans (minor_mod_bound hj w p (mem_filter.mp hp).2 z)
  have c : 5*(S.card:ℝ) ≤ 2*T := by exact_mod_cast (show 5*S.card ≤ 2*T by omega)
  have t0 : (0:ℝ) < T := by exact_mod_cast (show 0<T by omega)
  field_simp;linarith

lemma plain_row (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j) (ui : A i = pick i)
    (uj : A j = pick j) (nz : A.det ≠ 0) (h : ∀ i j, |A i j| ≤ T)
    (ht : 512 ≤ T) (room : 5*Fintype.card X ≤ T) (ct : (divisors A.det).card ≤ T) :
    ∃ w : X → Fin T, |A.det| ≤ |minorAt A i w| ∧
      ∀ p : Nat.Primes, vec (PF p) (unpack w) ∉ rows (PF p) A s := by
  haveI : NeZero T := ⟨by omega⟩
  let V := below T ∪ divisors A.det
  let f (p : Nat.Primes) (w : X → Fin T) := vec (PF p) (unpack w) ∈ rows (PF p) A s
  have vc : V.card ≤ 2*T := by
    have e : (below T).card ≤ T := by
      rw [below,card_subtype]
      apply (card_filter_le _ _).trans
      rw [Nat.card_Ico];omega
    exact (card_union_le _ _).trans (by omega)
  have old : pr (fun w => ∃ p ∈ V, f p w) ≤ 0.53 := by
    apply (pr_union V f (fun _ x => x)).trans
    apply le_trans _ (mixed_sieve ht vc)
    exact sum_le_sum fun p _ => box_bound (rows (PF p) A s) 2
      ((Nat.add_le_add_right (rows_rank_le _ _) 2).trans (enough_space hi hj ne))
  have late := once_more uj ne h ht room
  have slim : pr (fun w : X → Fin T => |minorAt A i w| < |A.det|) ≤ 0.01 := by
    apply (keep_minor ui).trans
    have t : (512:ℝ) ≤ T := by exact_mod_cast ht
    have l := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<512) t
    linarith
  have u : pr (fun w : X → Fin T => |minorAt A i w| < |A.det| ∨
      (∃ p ∈ V, f p w) ∨ lateFailure A i j w) < 1 := by
    apply lt_of_le_of_lt ((pr_or _ _).trans
      (add_le_add slim ((pr_or _ _).trans (add_le_add old late))))
    norm_num
  obtain ⟨w,good⟩ := pr_exists u
  have retain : |A.det| ≤ |minorAt A i w| := le_of_not_gt fun e => good (Or.inl e)
  refine ⟨w,retain,?_⟩
  intro p hp
  by_cases sm : p.val ≤ T
  · exact good (Or.inr (Or.inl ⟨p,mem_union_left _ (mem_below.mpr sm),hp⟩))
  by_cases z : (A.det : PF p) = 0
  · exact good (Or.inr (Or.inl ⟨p,mem_union_right _ ((mem_divisors nz).mpr z),hp⟩))
  have nn : minorAt A i w ≠ 0 := by
    intro z; rw [z,abs_zero] at retain;exact nz (abs_nonpos_iff.mp retain)
  have hz : (minorAt A i w : PF p) = 0 := dependent_row hi _ hp
  exact good (Or.inr (Or.inr ⟨p,(mem_divisors nn).mpr hz,lt_of_not_ge sm,z,dependent_row hj _ hp⟩))

def pairFee (X : Type) (L : ℕ) : X ⊕ Bool → ℕ := Sum.elim (fun _ => 0) (fun _ => L)

theorem basic_frame {H R D : ℕ} (size : Fintype.card X ≤ n) (b : Binary A)
    (nz : A.det ≠ 0) (df : deficiency A 1) (hd : (D:ℤ) ≤ |A.det|)
    (pt : 1 ≤ T) (ok : Allowed n T 2 99) (col : Codec (T/2) L)
    (ht : 512 ≤ H) (sc : T/2 ≤ H) (room : 5*(n+2) ≤ H) (row : Codec H R) :
    Frame D (n+2+R+2*L) := by
  haveI : NeZero H := ⟨by omega⟩
  obtain ⟨C,c,hc⟩ := box_columns size b nz df pt ok
  let V := BD.start A C
  have t : V.det = A.det := start_det C
  have card : Fintype.card (X ⊕ Bool) = Fintype.card X + 2 := by simp
  have ub : ∀ i j, |V i j| ≤ H := by
    have bit {a : ℤ} (q : Bit a) : |a| ≤ H := (digit_bound q 0).trans (by rw [pow_zero]; omega)
    rintro (i|i) (j|j)
    · exact bit (b i j)
    · exact (c i j).trans (by exact_mod_cast sc)
    · exact bit zero_bit
    exact bit (binary_one i j)
  have count : (divisors V.det).card ≤ H := by rw [t];have := divisor_half b;omega
  obtain ⟨w,det,good⟩ := plain_row (top_right true) (top_right false) (by simp)
    (start_bot C _ (bot_right true)) (start_bot C _ (bot_right false))
    (show V.det ≠ 0 by rw [t];exact nz) ub ht (by omega) count
  let B := V.updateRow (Sum.inr true) (unpack w)
  have e : insert (Sum.inr true) (topSet X Bool) = univ.erase (Sum.inr false) := by
    ext (i|i)
    · simp
    cases i <;> simp
  have prim := grow_primitive hc (top_right true) _ good
  rw [e] at prim
  have src : B (Sum.inr false) = pick (Sum.inr false) :=
    (updateRow_ne (by simp)).trans (start_bot C _ (bot_right _))
  have big : (D:ℤ) ≤ |cof B (Sum.inr false) (Sum.inr false)| := by
    rw [cof,←src,updateRow_eq_self]
    rw [←t] at hd
    exact hd.trans det
  have label : Labeled B (rowFee X R) (pairFee X L) := by
    intro i j
    unfold B; rw [updateRow_apply]
    split
    next eq =>
      subst i
      exact fun _ => Or.inl ⟨H,row,box_entry_bound w j⟩
    next ne =>
      intro h'
      rcases i with i|i <;> rcases j with j|j
      · exact (h' (b _ _)).elim
      · exact Or.inr ⟨_,col,c _ _⟩
      · exact (h' zero_bit).elim
      exact (h' (binary_one i j)).elim
  apply pack_frame label (primitive_iff_completion.mp prim) big
  simp [budget,rowFee,pairFee,Fintype.sum_sum_type]
  omega

end
end BD.Optim.Flex
