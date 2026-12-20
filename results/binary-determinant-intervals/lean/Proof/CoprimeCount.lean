import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A short factorization-free search for an integer coprime to a
specified modulus. Finite truncation by induction on a set of primes. -/
namespace BD.Sieve
open Finset
open scoped Classical
noncomputable section

variable {m p z L j : ℕ} {s : Finset ℕ}

def hits (s : Finset ℕ) (m z L : ℕ) :=
  (Ioc z (z+L)).filter (fun x => m ∣ x ∧ ∀ p ∈ s, ¬p ∣ x)

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-1/(p:ℝ))
def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+2/(p:ℝ))

lemma multiples (hm : 0 < m) :
    (hits ∅ m z L).card = (z+L)/m-z/m := by
  rw [← Nat.card_Ioc]
  symm
  refine card_bij' (fun a _ => a*m) (fun b _ => b/m) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨l,u⟩ := mem_Ioc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hm).mp l,
      (Nat.le_div_iff_mul_le hm).mp u⟩,dvd_mul_left _ _,by simp⟩
  · intro b hb
    obtain ⟨h,div,_⟩ := mem_filter.mp hb
    have e := Nat.div_mul_cancel div
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,e]
    exact mem_Ioc.mp h
  · intro a _
    exact Nat.mul_div_cancel _ hm
  intro b hb
  exact Nat.div_mul_cancel (mem_filter.mp hb).2.1

lemma raw_error (hm : 0 < m) :
    |((hits ∅ m z L).card:ℝ) - L/(m:ℝ)| ≤ 1 := by
  let a := z/m
  let b := (z+L)/m
  have cmp : a ≤ b := Nat.div_le_div_right (Nat.le_add_right _ _)
  have au : (a:ℝ)*m ≤ z := by exact_mod_cast Nat.div_mul_le_self z m
  have bu : (b:ℝ)*m ≤ z+L := by exact_mod_cast Nat.div_mul_le_self (z+L) m
  have al : (z:ℝ) < a*m+m := by exact_mod_cast Nat.lt_div_mul_add (a:=z) hm
  have bl : (z:ℝ)+L < b*m+m := by exact_mod_cast Nat.lt_div_mul_add (a:=z+L) hm
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  rw [multiples hm,Nat.cast_sub cmp,abs_le]
  change -1 ≤ (b:ℝ)-a-L/(m:ℝ) ∧ (b:ℝ)-a-L/(m:ℝ) ≤ 1
  constructor <;> field_simp <;> linarith

lemma remove_prime (co : p.Coprime m) :
    (hits (insert p s) m z L).card + (hits s (p*m) z L).card = (hits s m z L).card := by
  have sub : hits s (p*m) z L ⊆ hits s m z L := by
    intro x hx
    obtain ⟨l,h,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨l,dvd_of_mul_left_dvd h,b⟩
  have eq : hits (insert p s) m z L = hits s m z L \ hits s (p*m) z L := by
    ext x
    simp only [hits,mem_filter,mem_sdiff,forall_mem_insert]
    constructor
    · exact fun ⟨h,l,t,u⟩ => ⟨⟨h,l,u⟩,fun v => t (dvd_of_mul_right_dvd v.2.1)⟩
    exact fun ⟨⟨h,l,u⟩,v⟩ => ⟨h,l,fun t => v ⟨h,co.mul_dvd_of_dvd_of_dvd t l,u⟩,u⟩
  rw [eq]
  exact card_sdiff_add_card_eq_card sub

lemma cardinal_margin {p : ℕ} (a : ∀ i ∈ s, Nat.Prime i) (hp : Nat.Prime p)
    (lt : ∀ i ∈ s, i < p) : s.card + 2 ≤ p := by
  have inc : s ⊆ Ico 2 p := fun i hi => mem_Ico.mpr ⟨(a i hi).two_le,lt i hi⟩
  have t := card_le_card inc
  rw [Nat.card_Ico] at t
  have := hp.two_le
  omega

lemma density_range (a : ∀ i ∈ s, Nat.Prime i) :
    1/((s.card:ℝ)+1) ≤ density s ∧ density s ≤ 1 := by
  induction s using Finset.induction_on_max with
  | h0 => simp [density]
  | step p s lt ih =>
    have hp := a p (mem_insert_self _ _)
    have hs : ∀ i ∈ s, Nat.Prime i := fun i h => a i (mem_insert_of_mem h)
    obtain ⟨l,u⟩ := ih hs
    have ne : p ∉ s := fun t => (lt p t).false
    have margin : (s.card:ℝ)+2 ≤ p := by exact_mod_cast cardinal_margin hs hp lt
    have pp : (0:ℝ)<p := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
    have sp : 0 ≤ density s := (by positivity : 0 ≤ 1/((s.card:ℝ)+1)).trans l
    have eq : density (insert p s) = (1-1/(p:ℝ))*density s := prod_insert ne
    rw [card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,eq]
    constructor
    · calc
        _ = (1-1/((s.card:ℝ)+2))*(1/((s.card:ℝ)+1)) := by field_simp; ring
        _ ≤ _ := mul_le_mul (sub_le_sub_left (one_div_le_one_div_of_le
          (by positivity) margin) _) l (by positivity) (by
            rw [sub_nonneg,div_le_iff₀ pp]; linarith [Nat.cast_nonneg (α:=ℝ) s.card])
    exact (mul_le_of_le_one_left sp (sub_le_self _ (by positivity))).trans u

lemma weight_range (a : ∀ i ∈ s, Nat.Prime i) :
    1 ≤ weight s ∧ weight s ≤ ((s.card:ℝ)+1)^2 := by
  induction s using Finset.induction_on_max with
  | h0 => simp [weight]
  | step p s lt ih =>
    have hp := a p (mem_insert_self _ _)
    have hs : ∀ i ∈ s, Nat.Prime i := fun i h => a i (mem_insert_of_mem h)
    obtain ⟨l,u⟩ := ih hs
    have ne : p ∉ s := fun t => (lt p t).false
    have margin : (s.card:ℝ)+2 ≤ p := by exact_mod_cast cardinal_margin hs hp lt
    have pp : (0:ℝ)<p := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
    have eq : weight (insert p s) = (1+2/(p:ℝ))*weight s := prod_insert ne
    rw [card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,eq]
    constructor
    · exact one_le_mul_of_one_le_of_one_le (by simp; positivity) l
    calc
      _ ≤ (1+2/((s.card:ℝ)+1))*((s.card:ℝ)+1)^2 := by
        apply mul_le_mul _ u (by linarith) (by positivity)
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
      _ ≤ _ := by field_simp; linarith [Nat.cast_nonneg (α:=ℝ) s.card]

end
end BD.Sieve
