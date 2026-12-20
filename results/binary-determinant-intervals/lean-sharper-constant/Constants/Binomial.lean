import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! A finite, uniform concentration bound for a symmetric binomial
law modulo any positive modulus. Each noncentral multiple is charged
to a disjoint interval of p points nearer to the center. -/
namespace BD.Optim
open Real Finset
open scoped Classical
noncomputable section
variable {k p : ℕ}

lemma central_estimate (k : ℕ) :
    (Nat.centralBinom k:ℝ)^2 * (3*k+1:ℝ) ≤ (4^k:ℝ)^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e : ((k:ℝ)+1)*Nat.centralBinom (k+1) =
        2*(2*(k:ℝ)+1)*Nat.centralBinom k := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have d : (2*(2*(k:ℝ)+1))^2*(3*(k+1:ℝ)+1) ≤ ((k:ℝ)+1)^2*16*(3*k+1:ℝ) := by
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)^2)
    rw [←mul_assoc,←mul_pow,e,pow_succ (4:ℝ)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg (Nat.centralBinom k:ℝ)),
      mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ ((k:ℝ)+1)^2*16)]

lemma central_div (k : ℕ) :
    (Nat.centralBinom k:ℝ)/4^k ≤ 1 / √(3*k+1:ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity)]
  exact central_estimate k

lemma choose_rise {i j : ℕ} (a : i ≤ j) (b : j ≤ k) :
    (2*k).choose i ≤ (2*k).choose j := by
  induction j,a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

def centeredClass (p k : ℕ) :=
  (range (2*k+1)).filter (fun i => i ≡ k [MOD p])

def towards (k : ℕ) (u : ℕ × ℕ) := if u.1 < k then u.1+u.2 else u.1-u.2

lemma inward {i j : ℕ} (m : i ≡ k [MOD p]) (ne : i ≠ k) (lt : j < p) :
    (i < k ∧ i+j < k) ∨ (k < i ∧ k < i-j) := by
  have far : p ≤ |(k:ℤ)-i| := le_of_not_gt (fun e => ne (m.eq_of_abs_lt e))
  rw [le_abs] at far
  omega

lemma inward_mem {i j : ℕ} (hi : i ∈ (centeredClass p k).erase k) (lt : j < p) :
    towards k (i,j) ∈ range (2*k+1) ∧ (2*k).choose i ≤ (2*k).choose (towards k (i,j)) := by
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  obtain ⟨sz,m⟩ := mem_filter.mp mem
  rw [mem_range] at sz ⊢
  simp only [towards]
  rcases inward m ne lt with h|h
  · rw [if_pos h.1]
    exact ⟨by omega,choose_rise (by omega) (by omega)⟩
  rw [if_neg h.1.not_gt]
  refine ⟨by omega,?_⟩
  rw [←Nat.choose_symm (show i ≤ 2*k by omega),←Nat.choose_symm (show i-j ≤ 2*k by omega)]
  exact choose_rise (by omega) (by omega)

lemma inward_inj (p k : ℕ) :
    Set.InjOn (towards k) (↑((centeredClass p k).erase k ×ˢ range p) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ a ⟨l,u⟩ b eq
  simp only [mem_coe,mem_product,mem_erase,centeredClass,mem_filter,mem_range] at a b
  have f := inward a.1.2.2 a.1.1 a.2
  have g := inward b.1.2.2 b.1.1 b.2
  simp only [towards] at eq
  have h : i = l := (a.1.2.2.trans b.1.2.2.symm).eq_of_abs_lt (by
    rw [abs_lt]; split_ifs at eq <;> omega)
  subst l
  congr 1
  split_ifs at eq <;> omega

lemma residue_count (p k : ℕ) :
    (∑ i ∈ (centeredClass p k).erase k, (2*k).choose i)*p ≤ 4^k := by
  let I := (centeredClass p k).erase k ×ˢ range p
  have sub : I.image (towards k) ⊆ range (2*k+1) := by
    intro x hx
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hx
    exact (inward_mem (mem_product.mp ij).1 (mem_range.mp (mem_product.mp ij).2)).1
  have e : 4^k = ∑ i ∈ range (2*k+1), (2*k).choose i := by
    rw [Nat.sum_range_choose,pow_mul]; norm_num
  rw [e]
  apply le_trans _ (sum_le_sum_of_subset sub (f:=fun i => (2*k).choose i))
  rw [sum_image (inward_inj p k)]
  apply le_trans (b:=∑ ij ∈ I, (2*k).choose ij.1)
  · rw [sum_product]
    simp [Finset.mul_sum,mul_comm]
  apply sum_le_sum
  rintro ⟨i,j⟩ ij
  exact (inward_mem (mem_product.mp ij).1 (mem_range.mp (mem_product.mp ij).2)).2

theorem binomial_residues (hp : 0 < p) (k : ℕ) :
    (∑ i ∈ centeredClass p k, ((2*k).choose i:ℝ))/4^k ≤
      1/(p:ℝ) + 1/√(3*k+1:ℝ) := by
  have h : k ∈ centeredClass p k := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.ModEq.refl _⟩
  rw [←sum_erase_add _ _ h,add_div]
  refine add_le_add ?_ (central_div k)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast residue_count p k

end
end BD.Optim
