import Constants.Drive

/-! In one ordinary binary extension the primes still at defect two
can be confined to a fixed finite set. -/
namespace BD.Optim.Sieve
open Real Matrix Module Finset Submodule Presentation.DetRange Fast Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

lemma first (P : Ω → Prop) : pr (fun w : Ω × Ω => P w.1) = pr P := by
  simp only [pr,avg_prod,Fintype.expect_const]
lemma second (P : Ω → Prop) : pr (fun w : Ω × Ω => P w.2) = pr P := by
  simp only [pr,avg_prod,Fintype.expect_const]

lemma count_avg (V : Finset Nat.Primes) (R : Nat.Primes → Ω → Prop) :
    (𝔼 w, (↑(V.filter (fun p => R p w)).card:ℝ)) = ∑ p ∈ V, pr (R p) := by
  unfold pr;rw [←expect_sum_comm]
  apply expect_congr rfl
  intro w _
  simp [flag]

lemma count_limit (V : Finset Nat.Primes) (R : Nat.Primes → Ω → Prop)
    (P : Ω → Prop) (h : pr P ≤ 0.18) (pay : ∑ p ∈ V, pr (R p) ≤ 48) :
    ∃ w, ¬ P w ∧ (V.filter (fun p => R p w)).card ≤ 64 := by
  by_contra! no
  have t : 64 ≤ 𝔼 w, ((↑(V.filter (fun p => R p w)).card:ℝ)+64*flag (P w)) := by
    apply le_expect univ_nonempty
    intro w _
    by_cases hw : P w
    · rw [flag_of _ hw,mul_one];exact le_add_of_nonneg_left (by positivity)
    rw [flag_not _ hw,mul_zero,add_zero]
    exact_mod_cast (no _ hw).le
  rw [expect_add_distrib,←mul_expect,count_avg] at t
  unfold pr at h
  linarith only [h,pay,t]

abbrev Pairing (X : Type) (a : ℕ) := Seeds X a × Seeds X a
def danger (A : Matrix X X ℤ) (p : Nat.Primes) (w : Pairing X 1) :=
  if 2 ≤ defect A p then loses A p w.1 ∨ loses Aᵀ p w.2 else loses A p w.1 ∧ loses Aᵀ p w.2
def fatal (A : Matrix X X ℤ) (p : Nat.Primes) (w : Pairing X 1) :=
  2 ≤ defect A p ∧ loses A p w.1 ∧ loses Aᵀ p w.2

def ε (n : ℕ) := 1/√(3*↑(n/128:ℕ)+1:ℝ)
lemma eps_bound (hn : 65536 ≤ n) : √(n:ℝ)*ε n ≤ 6.6 := by
  unfold ε
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  have l : (100:ℝ)*n ≤ 4356*(3*↑(n/128:ℕ)+1:ℝ) := by
    exact_mod_cast (show 100*n ≤ 4356*(3*(n/128)+1) by omega)
  linarith

lemma cull_price (hn : 65536 ≤ n) (r : Robust A (protectedWidth n))
    (p : Nat.Primes) (pos : 0 < d) (hi : d ≤ 2) (u : d ≤ defect A p) :
    pr (loses (a:=1) A p) ≤ (invp p+ε n)^d := by
  have room : 2*(n/128)*d ≤ protectedWidth n :=
    (Nat.mul_le_mul_left _ hi).trans (by unfold protectedWidth;omega)
  exact robust_hit r p u pos (by omega) room (by simp)


lemma pr_both (hn : 65536 ≤ n) (r : Strong A (protectedWidth n))
    (p : Nat.Primes) (pos : 0 < d) (hi : d ≤ 2) (u : d ≤ defect A p) :
    pr (fun w : Pairing X 1 => loses A p w.1 ∧ loses Aᵀ p w.2) ≤ (invp p+ε n)^(2*d) := by
  rw [pr_together,two_mul,pow_add]
  exact mul_le_mul (cull_price hn r.1 p pos hi u)
    (cull_price hn r.2 p pos hi (by rw [defect_transpose];exact u))
    (pr_nn _) (pow_nonneg (add_nonneg (invp_pos _).le (by unfold ε;positivity)) _)

lemma danger_cost (hn : 65536 ≤ n) (r : Strong A (protectedWidth n))
    (p : Nat.Primes) (u : 0 < defect A p) :
    pr (danger A p) ≤ 2*(invp p+ε n)^2 := by
  unfold danger
  by_cases d : 2 ≤ defect A p
  · simp only [if_pos d]
    apply (pr_or _ _).trans
    rw [first,second,two_mul]
    exact add_le_add (cull_price hn r.1 p (by decide) le_rfl d)
      (cull_price hn r.2 p (by decide) le_rfl (by rw [defect_transpose];exact d))
  simp only [if_neg d]
  exact (pr_both hn r p (by decide) (by decide) (show 1 ≤ defect A p from u)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

lemma fatal_cost (hn : 65536 ≤ n) (r : Strong A (protectedWidth n)) (p : Nat.Primes) :
    pr (fatal A p) ≤ (invp p+ε n)^4 := by
  by_cases d : 2 ≤ defect A p
  · exact (pr_mono (fun _ hw => hw.2)).trans (pr_both hn r p (by decide) le_rfl d)
  rw [pr_false (fun _ hw => d hw.1)]
  exact pow_nonneg (add_nonneg (invp_pos _).le (by unfold ε;positivity)) _

theorem draw_pair (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n)
    (s : Sound A n 2) :
    ∃ w : Pairing X 1, Fresh Aᵀ (protectedWidth n) (signal w.1) ∧
      Fresh A (protectedWidth n) (signal w.2) ∧
      (∀ p ∈ divisors A.det, ¬fatal A p w) ∧
      ((divisors A.det).filter (fun p => danger A p w)).card ≤ 64 := by
  let V := divisors A.det
  let P (w : Pairing X 1) := ¬Fresh Aᵀ (protectedWidth n) (signal w.1) ∨
    ¬Fresh A (protectedWidth n) (signal w.2) ∨ ∃ p ∈ V, fatal A p w
  have cap : 40*V.card ≤ 21*n := by
    have := divisor_half s.binary;unfold V;omega
  have pe : 0 ≤ ε n := by unfold ε;positivity
  have early : pr P ≤ 0.18 := by
    apply (pr_or _ _).trans
    apply le_trans (add_le_add le_rfl (pr_or _ _))
    rw [first (fun w : Seeds X 1 => ¬Fresh Aᵀ (protectedWidth n) (signal w)),second (fun w : Seeds X 1 => ¬Fresh A (protectedWidth n) (signal w))]
    apply le_trans (add_le_add
      (Fast.fresh_bits hn s.low (by decide : 0 < 1) (by decide) (A:=Aᵀ) (fun i j => s.binary j i))
      (add_le_add (Fast.fresh_bits hn s.low (by decide : 0 < 1) (by decide) s.binary)
        ((pr_union V (fatal A) (fun _ hw => hw)).trans
          ((sum_le_sum (fun p _ => fatal_cost hn s.dist p)).trans
            (Fast.aggregate hn cap 2 pe (eps_bound hn))))))
    norm_num [Fast.mass,quad]
  have pay : ∑ p ∈ V, pr (danger A p) ≤ 48 := by
    apply (sum_le_sum (s:=V) (fun p hp => danger_cost hn s.dist p
      (missing_prime _ hp s.nz))).trans
    rw [←mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (Fast.aggregate hn cap 0 pe (eps_bound hn))
      (by norm_num : (0:ℝ)≤2))
    norm_num [Fast.mass,quad]
  obtain ⟨w,ok,count⟩ := count_limit V (danger A) P early pay
  unfold P at ok
  push Not at ok
  exact ⟨w,ok.1,ok.2.1,ok.2.2,count⟩



def remaining (A : Matrix X X ℤ) := (divisors A.det).filter (fun p => 2 ≤ defect A p)

theorem cull (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n) (s : Sound A n 2) :
    ∃ B : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ, Sound B n 2 ∧
      (remaining B).card ≤ 64 ∧ |A.det| ≤ 2*|B.det| := by
  obtain ⟨w,fx,fy,ok,small⟩ := draw_pair hn hi s
  let x := signal w.1
  let y := signal w.2
  obtain ⟨z,bz,q⟩ := choose_corner A x y
  let B := adjoin A x y z
  have bn : Binary B := by
    rintro (i|u) (j|v)
    · exact s.binary i j
    · exact signal_bit w.2 i
    · exact signal_bit w.1 j
    exact bz
  have nz : B.det ≠ 0 := by
    intro e;change _ ≤ 2*|B.det| at q;rw [e,abs_zero,mul_zero] at q
    exact s.nz (abs_nonpos_iff.mp q)
  have st : Strong B (protectedWidth n) := by
    refine ⟨robust_extend s.dist.1 fy _ _,?_⟩
    unfold B;rw [transpose_extend];exact robust_extend s.dist.2 fx _ _
  have mem (p) (hp : 2 ≤ defect B p) : p ∈ divisors A.det := by
    apply (mem_divisors s.nz).mpr
    apply defect_positive.mp
    have low : defect B p ≤ defect A p + 1 := defect_adjoin _ _ _ _ _
    omega
  have df : deficiency B 2 := by
    intro p
    have low : defect B p ≤ defect A p + 1 := defect_adjoin _ _ _ _ _
    by_cases h : 2 ≤ defect A p
    · exact (defect_either A x y z p (fun e => ok p
        ((mem_divisors s.nz).mpr (defect_positive.mp (by omega))) ⟨h,e⟩)).trans (s.defic p)
    omega
  refine ⟨B,⟨s.low.trans (by simp),bn,nz,st,df⟩,le_trans (card_le_card ?_) small,q⟩
  intro p hp
  have u := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem p u,?_⟩
  unfold danger
  split
  · by_contra! h
    have down : defect B p+1 ≤ defect A p := defect_adjoin_two _ _ _ _ p h.1 h.2
    have := s.defic p;omega
  · by_contra h
    have := defect_either A x y z p h
    change defect B p ≤ _ at this
    omega


end
end BD.Optim.Sieve
