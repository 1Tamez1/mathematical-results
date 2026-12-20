import Constants.TaxSum

/-! Selection and determinant safety for the preparatory extension. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
open Fast Flex
variable {q : Nat.Primes}

def short (A : Matrix X X ℤ) (w : Sample X) (i : Fin 256) :=
  |(block A w i).det| < |A.det|

lemma short_cost (A : Matrix X X ℤ) (w : Sample X) :
    pr (short A w) ≤ 2/(↑(256:ℕ):ℝ) := by
  let f (i) := (block A w i).det
  have far (i j : Fin 256) (ne : i ≠ j) : |A.det| ≤ |f i - f j| := by
    have d : i.val ≠ j.val := fun e => ne (Fin.ext e)
    have h : (1:ℤ) ≤ |(i.val:ℤ) - j.val| := by
      have := abs_pos.mpr (sub_ne_zero.mpr (show (i.val:ℤ) ≠ j.val by exact_mod_cast d))
      omega
    unfold f block
    rw [big_corner _ _ _ (i.val:ℤ),big_corner _ _ _ (j.val:ℤ),add_sub_add_left_eq_sub,←sub_mul,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) h
  let P (i) := 0 ≤ f i ∧ f i < |A.det|
  let Q (i) := f i < 0 ∧ -f i < |A.det|
  have u : pr P ≤ 1/(↑(256:ℕ):ℝ) := by
    apply pr_unique
    intro i j hi hj
    by_contra ne
    unfold P at hi hj
    exact (far i j ne).not_gt (abs_lt.mpr (by omega))
  have v : pr Q ≤ 1/(↑(256:ℕ):ℝ) := by
    apply pr_unique
    intro i j hi hj
    by_contra ne
    unfold Q at hi hj
    exact (far i j ne).not_gt (abs_lt.mpr (by omega))
  apply le_trans _ ((pr_or P Q).trans ((add_le_add u v).trans (by exact le_of_eq (by ring))))
  apply pr_mono
  intro i hi
  change |f i| < _ at hi
  unfold P Q
  rw [abs_lt] at hi
  omega

def clean (A : Matrix X X ℤ) (n : ℕ) (w : Sample X) :=
  safe A n w ∧ Fresh Aᵀ (protectedWidth n) (signal w.1)

theorem clean_cost (hn : 65536 ≤ n) (s : Fast.Sound A n 1) :
    pr (fun w => ¬ clean A n w) ≤ 2/4096 := by
  let L (w : Seeds X 64) := ¬ Fresh Aᵀ (protectedWidth n) (signal w)
  let R (w : Seeds X 64) := ¬ Fresh A (protectedWidth n) (signal w)
  apply le_trans (b:=pr (fun z : Sample X => L z.1 ∨ R z.2))
  · apply pr_mono
    intro z h
    by_cases c : safe A n z
    · exact Or.inl (fun u => h ⟨c,u⟩)
    exact Or.inr c
  apply (pr_or _ _).trans
  rw [Sieve.first L,Sieve.second R]
  apply le_trans (add_le_add
    (Fast.fresh_bits hn s.low (by decide : 0 < 64) (by decide) (A:=Aᵀ) (fun i j => s.binary j i))
    (Fast.fresh_bits hn s.low (by decide : 0 < 64) (by decide) s.binary))
  norm_num

theorem choose_pair (hn : 2^26 ≤ n) (hi : 20*Fintype.card X ≤ 21*n) (s : Fast.Sound A n 1) :
    ∃ (w : Sample X) (i : Fin 256), clean A n w ∧ |A.det| ≤ |(block A w i).det| ∧
       ∑ p ∈ watch A n, tax A n p w i ≤ 0.97 := by
  let G (w : Sample X) (i) := ∑ p ∈ watch A n, tax A n p w i
  have t := total hn hi s
  change (𝔼 w, 𝔼 i, G w i) ≤ _ at t
  have u : (𝔼 w, 𝔼 i, flag (short A w i)) ≤ 2/(↑(256:ℕ):ℝ) :=
    expect_le univ_nonempty fun w _ => short_cost A w
  have v := clean_cost (by omega : 65536 ≤ n) s
  unfold pr at v
  by_contra! no
  have l : 0.97 ≤ 𝔼 w, 𝔼 i, (G w i+flag (short A w i)+flag (¬ clean A n w)) := by
    apply le_expect univ_nonempty;intro w _
    apply le_expect univ_nonempty;intro i _
    have z : 0 ≤ G w i := sum_nonneg fun p _ => tax_nn A n p w i
    by_cases a : clean A n w
    · by_cases b : short A w i
      · rw [flag_of _ b];linarith [flag_nn (¬ clean A n w)]
      have := no w i a (le_of_not_gt b)
      change 0.97 < G w i at this
      linarith [flag_nn (short A w i),flag_nn (¬clean A n w)]
    rw [flag_of _ a]
    linarith [flag_nn (short A w i)]
  simp_rw [expect_add_distrib,Fintype.expect_const] at l
  norm_num at u;linarith only [t,u,v,l]

end
end BD.Optim.Duplex
