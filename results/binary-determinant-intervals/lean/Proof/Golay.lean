import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Disjoint complementary sequences. The calculations hold in every
commutative ring, including the integral algebra of a finite cyclic group. -/
namespace BD.Seq
open Finset
noncomputable section

abbrev Word (m : ℕ) := Fin m → ℤ

def unitSign (x : ℤ) := x = 1 ∨ x = -1
def disjoint (a b : ℤ) := (unitSign a ∧ b = 0) ∨ (a = 0 ∧ unitSign b)

variable {m n : ℕ} {R : Type} [CommRing R] {z w : R}

def eval (a : Word n) (z : R) := ∑ i, (a i:R) * z^i.val
def flip (a : Word n) : Word n := fun i => a i.rev

def Golay (n : ℕ) :=
  ∃ a b : Word n, (∀ i, disjoint (a i) (b i)) ∧
    ∀ (T : Type) [CommRing T] (x y : T), x*y = 1 →
      eval a x * eval a y + eval b x * eval b y = (n:T)

def tensor (a : Word m) (b : Word n) : Word (m*n) :=
  fun i => a (finProdFinEquiv.symm i).1 * b (finProdFinEquiv.symm i).2

lemma eval_add (a b : Word n) (z : R) : eval (a+b) z = eval a z + eval b z := by
  simp [eval,add_mul,sum_add_distrib]

lemma eval_sub (a b : Word n) (z : R) : eval (a-b) z = eval a z - eval b z := by
  simp [eval,sub_mul,sum_sub_distrib]

lemma eval_flip (a : Word n) (h : z*w = 1) :
    eval (flip a) z = z^(n-1) * eval a w := by
  unfold eval
  rw [← Equiv.sum_comp Fin.revPerm, mul_sum]
  apply sum_congr rfl
  intro i _
  have ep : z^i.val * w^i.val = 1 := by rw [←mul_pow,h,one_pow]
  have e : z^i.rev.val = z^(n-1)*w^i.val := by
    conv => rhs; rw [show n-1 = i.rev.val+i.val by rw [Fin.val_rev]; omega,
      pow_add,mul_assoc,ep,mul_one]
  change (a i.rev.rev:R) * z^i.rev.val = _
  rw [Fin.rev_rev,e]
  ring

lemma eval_tensor (a : Word m) (b : Word n) (z : R) :
    eval (tensor a b) z = eval a (z^n) * eval b z := by
  unfold eval
  rw [←finProdFinEquiv.sum_comp,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold tensor
  rw [Equiv.symm_apply_apply]
  change ((a i * b j:ℤ):R)*z^(j.val+n*i.val) = _
  rw [pow_add,pow_mul,Int.cast_mul]
  ring

lemma combine_scalar {a b c d e f : ℤ} (h : disjoint a b) (g : disjoint c d)
    (k : disjoint e f) : disjoint (a*c + b*f) (a*d - b*e) := by
  rcases h with ⟨h,rfl⟩|⟨rfl,h⟩
  · rcases h with rfl|rfl <;> rcases g with ⟨g,rfl⟩|⟨rfl,g⟩ <;>
      rcases g with rfl|rfl <;> norm_num [unitSign,disjoint]
  rcases h with rfl|rfl <;> rcases k with ⟨k,rfl⟩|⟨rfl,k⟩ <;>
    rcases k with rfl|rfl <;> norm_num [unitSign,disjoint]

lemma pair_product (a b c d A B C D x y : R) (h : x*y = 1) :
    (a*c+b*(x*D))*(A*C+B*(y*d)) + (a*d-b*(x*C))*(A*D-B*(y*c)) =
      (a*A+b*B)*(c*C+d*D) := by
  calc
    _ = (a*A+b*B*(x*y))*(c*C+d*D) := by ring
    _ = _ := by rw [h,mul_one]

theorem Golay.mul (h : Golay m) (g : Golay n) : Golay (m*n) := by
  obtain ⟨a,b,t,u⟩ := h
  obtain ⟨c,d,v,r⟩ := g
  refine ⟨tensor a c + tensor b (flip d),tensor a d - tensor b (flip c),?_,?_⟩
  · intro l
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
    simp only [Pi.add_apply,Pi.sub_apply,tensor,flip,Equiv.symm_apply_apply]
    exact combine_scalar (t i) (v j) (v j.rev)
  intro T _ x y hxy
  have hyx : y*x = 1 := (mul_comm _ _).trans hxy
  have hx (i : ℕ) : x^i*y^i = 1 := by rw [←mul_pow,hxy,one_pow]
  simp only [eval_add,eval_sub,eval_tensor,eval_flip _ hxy,eval_flip _ hyx]
  rw [pair_product _ _ _ _ _ _ _ _ _ _ (hx (n-1)),u T _ _ (hx n),r T _ _ hxy,Nat.cast_mul]

theorem Golay.one : Golay 1 := by
  refine ⟨fun _ => 1,fun _ => 0,fun _ => Or.inl ⟨Or.inl rfl,rfl⟩,?_⟩
  intro T _ x y _
  simp [eval]

theorem Golay.pow (h : Golay n) (i : ℕ) : Golay (n^i) := by
  induction i with
  | zero => rw [pow_zero]; exact Golay.one
  | succ i ih => rw [pow_succ]; exact ih.mul h

end
end BD.Seq
