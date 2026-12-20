import Proof.Ten
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-! Cyclic correlations as coefficients of products in the integral
group algebra. Disjoint intervals are handled separately. -/
namespace BD.Seq
open Finset
noncomputable section

variable {N m : ℕ} [NeZero N]
abbrev Wave (N : ℕ) := ZMod N → ℤ
abbrev Cyclic (N : ℕ) := AddMonoidAlgebra ℤ (ZMod N)

def corr (p r : Wave N) (d : ZMod N) := ∑ x, p x * r (x+d)
def bar (p : Wave N) : Wave N := fun x => p (-1-x)
def move (t : ZMod N) (p : Wave N) : Wave N := fun x => p (x-t)

lemma corr_bar (p r : Wave N) (d : ZMod N) :
    corr (bar p) (bar r) d = corr r p d := by
  apply Fintype.sum_equiv (Equiv.subLeft (-1-d)) _ _
  intro x
  change p (-1-x) * r (-1-(x+d)) = r (-1-d-x) * p (-1-d-x+d)
  rw [show (-1:ZMod N)-(x+d) = -1-d-x by ring,
      show (-1:ZMod N)-d-x+d = -1-x by ring,mul_comm]

lemma corr_move (p r : Wave N) (d t : ZMod N) :
    corr (move t p) (move t r) d = corr p r d := by
  apply Fintype.sum_equiv (Equiv.addRight (-t)) _ _
  intro x
  change p (x-t) * r (x+d-t) = p (x + -t) * r (x + -t + d)
  rw [sub_eq_add_neg,show x+d-t = x + -t + d by ring]

lemma corr_add_sub (p r : Wave N) (d : ZMod N) :
    corr (p+r) (p+r) d + corr (p-r) (p-r) d = 2*(corr p p d + corr r r d) := by
  unfold corr
  rw [←sum_add_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

def mon (s : ZMod N) : Cyclic N := AddMonoidAlgebra.single s 1

omit [NeZero N] in
lemma mon_add (s t : ZMod N) : mon s * mon t = mon (s+t) := by
  simp [mon,AddMonoidAlgebra.single_mul_single]

omit [NeZero N] in
lemma mon_pow (s : ZMod N) (i : ℕ) : mon s ^ i = mon ((i:ZMod N)*s) := by
  simp [mon,AddMonoidAlgebra.single_pow,nsmul_eq_mul]

omit [NeZero N] in
lemma mon_unit : mon (1:ZMod N) * mon (-1) = 1 := by
  rw [mon_add,add_neg_cancel]
  exact AddMonoidAlgebra.one_def.symm

def encode (s : ZMod N) (p : Wave N) : Cyclic N :=
  ∑ x, AddMonoidAlgebra.single (x*s) (p x)

omit [NeZero N] in
lemma coeff_sum {I : Type} (S : Finset I) (f : I → Cyclic N) (x : ZMod N) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, (f i) x :=
  Finsupp.finset_sum_apply S f x

lemma encode_apply (p : Wave N) (i : ZMod N) : (encode 1 p) i = p i := by
  simp [encode,coeff_sum,AddMonoidAlgebra.single_apply]

lemma corr_coeff (p r : Wave N) (d : ZMod N) :
    (encode (-1) p * encode 1 r) d = corr p r d := by
  rw [encode,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,encode_apply,mul_neg_one,neg_neg]

def pad (N : ℕ) (a : Word m) : Wave N :=
  fun x => ∑ i, if (i.val:ZMod N) = x then a i else 0

lemma encode_pad (a : Word m) (s : ZMod N) : encode s (pad N a) = eval a (mon s) := by
  unfold encode pad eval
  have sm (v : ZMod N) (f : Fin m → ℤ) :
      AddMonoidAlgebra.single v (∑ i, f i) =
        ∑ i, (AddMonoidAlgebra.single v (f i) : Cyclic N) := by
    ext x
    rw [coeff_sum]
    simp only [AddMonoidAlgebra.single_apply]
    split <;> simp
  simp only [sm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single (i.val:ZMod N)]
  · rw [if_pos rfl,mon_pow,mon,AddMonoidAlgebra.intCast_def,
        AddMonoidAlgebra.single_mul_single,zero_add,mul_one,Int.cast_id]
  intro j hj
  rw [if_neg (Ne.symm hj)]
  simp

lemma golay_corr (h : Golay m) (N : ℕ) [NeZero N] :
    ∃ a b : Word m, (∀ i, unitSign (a i)) ∧ (∀ i, unitSign (b i)) ∧
    ∀ d : ZMod N, corr (pad N a) (pad N a) d + corr (pad N b) (pad N b) d =
        if d = 0 then 2*(m:ℤ) else 0 := by
  obtain ⟨a,b,t,u,h⟩ := signed_pair h
  refine ⟨a,b,t,u,?_⟩
  intro d
  have v := h (Cyclic N) (mon (-1)) (mon 1) ((mul_comm _ _).trans mon_unit)
  rw [←corr_coeff,←corr_coeff,encode_pad,encode_pad,encode_pad,encode_pad]
  change (eval a (mon (-1:ZMod N)) * eval a (mon 1) +
    eval b (mon (-1)) * eval b (mon 1) : Cyclic N) d = _
  rw [v,show (2:Cyclic N)*m = ((2*m:ℕ):Cyclic N) by simp,AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_apply]
  simp [eq_comm]

end
end BD.Seq
