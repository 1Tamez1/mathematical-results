import Constants.SingleProj
import Constants.DuplexHit

/-! A preparatory border with low reciprocal weight. An increase to defect
two costs one, while defect one costs the inverse prime. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
open Fast Flex
variable {q : Nat.Primes}

abbrev Sample (X : Type) := Seeds X 64 × Seeds X 64
def block (A : Matrix X X ℤ) (w : Sample X) (i : Fin 256) :=
  adjoin A (signal w.1) (signal w.2) i.val

def safe (A : Matrix X X ℤ) (n : ℕ) (w : Sample X) :=
  Fresh A (protectedWidth n) (signal w.2)

def fee (q : Nat.Primes) (d : ℕ) := if 2 ≤ d then (1:ℝ) else invp q * flag (0 < d)
def tax (A : Matrix X X ℤ) (n : ℕ) (q : Nat.Primes) (w : Sample X) (i : Fin 256) :=
  if safe A n w then fee q (defect (block A w i) q) else 0

def err (n : ℕ) := 1/√(3*↑(32*(n/32):ℕ)+1:ℝ)

lemma tax_nn (A : Matrix X X ℤ) (n : ℕ) (q : Nat.Primes) (w : Sample X) (i : Fin 256) :
    0 ≤ tax A n q w i := by
  unfold tax fee;split_ifs
  · exact zero_le_one
  · exact mul_nonneg (invp_pos _).le (flag_nn _)
  exact le_rfl

lemma err_bound (hn : 65536 ≤ n) : √(n:ℝ)*err n ≤ 0.59 := by
  unfold err;apply ray_scale (by norm_num)
  have l : (10000:ℝ)*n ≤ 3481*(3*↑(32*(n/32):ℕ)+1:ℝ) := by
    exact_mod_cast (show 10000*n ≤ 3481*(3*(32*(n/32))+1) by omega)
  linarith

lemma single_hit (hn : 65536 ≤ n) (h : Robust A (protectedWidth n)) (d : 1 ≤ defect A q) :
    pr (loses (a:=64) A q) ≤ invp q+err n := by
  rw [←pow_one (invp q+err n)]
  exact robust_hit h q d (by decide) (by omega : 0 < n/32)
    (by unfold protectedWidth;omega) (by omega)

lemma risk_upper (q : Nat.Primes) : risk 256 q.val ≤ invp q+1/256 := by
  have h : (0:ℝ) < q.val := by exact_mod_cast q.property.pos
  have t := floor_cast (m:=255) q.property.pos
  unfold risk hits invp
  norm_num only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at t ⊢
  change ((↑(255/q.val:ℕ):ℝ)+1)/256 ≤ _
  apply le_trans (div_le_div_of_nonneg_right (add_le_add t le_rfl) (by norm_num : (0:ℝ) ≤ 256))
  field_simp;linarith

lemma loss_bound (s : Fast.Sound A n 1) (hq : 1 ≤ defect A q) (w : Sample X) :
    (𝔼 i, tax A n q w i) ≤
      invp q * (flag (loses A q w.1)+flag (loses Aᵀ q w.2)) +
        (1/256)*flag (loses A q w.1 ∧ loses Aᵀ q w.2) := by
  have eq : defect A q = 1 := le_antisymm (s.defic q) hq
  have base : 0 ≤ invp q := (invp_pos _).le
  by_cases both : loses A q w.1 ∧ loses Aᵀ q w.2
  · rw [flag_of _ both.1,flag_of _ both.2,flag_of _ both]
    have cmp (i) : tax A n q w i ≤ invp q+flag (defect A q < defect (block A w i) q) := by
      unfold tax;split
      · unfold fee;split
        next h =>
          rw [flag_of _ (by omega : defect A q < defect (block A w i) q)]
          linarith
        exact (mul_le_of_le_one_right base (flag_le _)).trans (le_add_of_nonneg_right (flag_nn _))
      exact add_nonneg base (flag_nn _)
    have b := expect_le_expect (s:=univ) (fun i _ => cmp i)
    rw [expect_add_distrib,Fintype.expect_const] at b
    have sc : Scatters (fun i : Fin 256 => (i.val:ℤ)) := by intro p i j;simp
    have c := (corner_risk A (signal w.1) (signal w.2) q sc).trans (risk_upper _)
    apply b.trans
    exact (add_le_add le_rfl c).trans (by exact le_of_eq (by ring))
  rw [flag_not _ both,mul_zero,add_zero]
  apply expect_le univ_nonempty
  intro i _
  have small : defect (block A w i) q ≤ 1 :=
    (defect_either A _ _ _ q both).trans eq.le
  unfold tax;split
  · unfold fee;rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ base
    by_cases x : loses A q w.1
    · rw [flag_of _ x];exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
    by_cases y : loses Aᵀ q w.2
    · rw [flag_of _ y];exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
    have low : defect (block A w i) q + 1 ≤ defect A q := defect_adjoin_two _ _ _ _ q x y
    rw [flag_not _ (by omega : ¬0 < defect (block A w i) q)]
    exact add_nonneg (flag_nn _) (flag_nn _)
  exact mul_nonneg base (add_nonneg (flag_nn _) (flag_nn _))


def basePrice (n : ℕ) (q : Nat.Primes) := 2*invp q^2 + 2*err n*invp q

theorem old_bill (hn : 65536 ≤ n) (s : Fast.Sound A n 1) (hq : 1 ≤ defect A q) :
    (𝔼 w, 𝔼 i, tax A n q w i) ≤ basePrice n q + (1/256)*(invp q+err n)^2 := by
  apply (expect_le_expect (s:=univ) (fun w _ => loss_bound s hq w)).trans
  rw [expect_add_distrib,←mul_expect,expect_add_distrib,←mul_expect]
  change invp q*(pr (fun z : Sample X => loses A q z.1)+pr (fun z : Sample X => loses Aᵀ q z.2))+
    (1/256)*pr (fun z : Sample X => loses A q z.1 ∧ loses Aᵀ q z.2) ≤ _
  rw [Sieve.first,Sieve.second,pr_together]
  have x := single_hit hn s.dist.1 hq
  have y := single_hit hn s.dist.2 (q:=q) (by rw [defect_transpose];exact hq)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add x y) (invp_pos _).le)
    (mul_le_mul_of_nonneg_left (mul_le_mul x y (pr_nn _) ((pr_nn _).trans x))
      (by norm_num : (0:ℝ) ≤ 1/256)))
  unfold basePrice;exact le_of_eq (by ring)

theorem new_bill (hn : 65536 ≤ n) (s : Fast.Sound A n 1) (hq : defect A q = 0) :
    (𝔼 w, 𝔼 i, tax A n q w i) ≤ basePrice n q := by
  rw [avg_prod,expect_comm]
  apply expect_le univ_nonempty
  intro v _
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro i _
  by_cases fr : Fresh A (protectedWidth n) (signal v)
  case neg =>
    simp only [tax,safe,if_neg fr,Fintype.expect_const]
    unfold basePrice err;have := invp_pos q;positivity
  let P (u : Seeds X 64) :=
    vec (PF q) (rim (signal u) i.val) ∈ rspace (PF q) (wide A (col1 (signal v)))
  have cmp (u) : tax A n q (u,v) i ≤ invp q * flag (P u) := by
    have low : defect (block A (u,v) i) q ≤ defect A q+1 := defect_adjoin _ _ _ _ _
    unfold tax safe;rw [if_pos fr,fee,if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left (flag_mono _) (invp_pos _).le
    intro e
    exact (corner_stuck A _ _ _ q (hq.symm ▸ e)).1
  apply (expect_le_expect (s:=univ) (fun u _ => cmp u)).trans
  rw [←mul_expect]
  have cost : pr P ≤ invp q+err n := by
    rw [←pow_one (invp q+err n)]
    exact single_projection q s.dist.1 fr i.val (by omega : 0 < n/32)
      (by unfold protectedWidth;omega) (by omega)
  apply (mul_le_mul_of_nonneg_left cost (invp_pos _).le).trans
  unfold basePrice
  nlinarith only [sq_nonneg (invp q),mul_nonneg (invp_pos q).le (show 0 ≤ err n by unfold err;positivity)]


end
end BD.Optim.Duplex
