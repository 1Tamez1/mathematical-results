import Presentation.Capacity
import Mathlib.Data.Nat.Log

/-! A consecutive interval for every sufficiently large order, with
exponential loss relative to the Hadamard bound. All inequalities are
on natural numbers. The proof uses only dyadic blocks. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {m n k e D : ℕ}

def Powers (L : List ℕ) (k : ℕ) :=
  ∀ d ∈ L, (∃ i : ℕ, d = 2^i) ∧ d ≤ 2^k

lemma Powers.next {L : List ℕ} (h : Powers L k) : Powers L (k+1) :=
  fun d hd => ⟨(h d hd).1,(h d hd).2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma allocate (k m : ℕ) (p : m < 2^k) :
    ∃ (L : List ℕ) (e : ℕ), Powers L k ∧ cost L ≤ 8*m ∧ volume L = 2^e ∧
      4*k*m ≤ e + 8*2^k + k*k := by
  induction k generalizing m with
  | zero =>
    exact ⟨[],0,by simp [Powers],by simp [cost],by simp [volume],by simp⟩
  | succ k ih =>
    rw [pow_succ] at p ⊢
    by_cases small : m < 2^k
    · obtain ⟨L,e,v,b,c,h⟩ := ih m small
      refine ⟨L,e,v.next,b,c,?_⟩
      nlinarith only [h,small]
    let r := m-2^k
    have eq : m = r+2^k := by unfold r; omega
    obtain ⟨L,e,v,b,c,h⟩ := ih r (by omega)
    have pos : 0 < 2^k := by positivity
    refine ⟨2^k::L,k*(4*2^k-2)+e,?_,?_,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with z|z
      · subst d
        exact ⟨⟨k,rfl⟩,by rw [pow_succ]; omega⟩
      exact v.next d z
    · change 8*2^k-1 + cost L ≤ _
      omega
    · change (2^k)^(4*2^k-2) * volume L = _
      rw [c,←pow_mul,←pow_add]
    have x : k*(4*2^k-2)+k*2 = k*(4*2^k) := by
      rw [← Nat.mul_add]; congr 1; omega
    nlinarith only [h,p,x,congrArg (fun z => k*z) eq]

lemma overhead (k : ℕ) (h : 8 ≤ k) : 4*k*k+10*k ≤ 4*2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

lemma clean_range (hk : 8 ≤ k) (lo : 4*2^k ≤ n) (hi : n < 8*2^k)
    (bound : D^2 * 2^(8*n) ≤ n^n) : Realized n D := by
  let m := (n-3-2*k)/8
  have line := (overhead k hk).trans lo
  have space : 3+2*k ≤ n := by omega
  have p : m < 2^k := by unfold m; omega
  have left : 8*m+3+2*k ≤ n := by unfold m; omega
  have right : n ≤ 8*m+10+2*k := by unfold m; omega
  obtain ⟨L,e,v,b,c,h⟩ := allocate k m p
  have exp : (k+3)*n ≤ 2*e+8*n := by
    nlinarith only [line,lo,h,Nat.mul_le_mul_left k right]
  have low : D < 2^e := by
    by_contra! contra
    have sub : n < 2^(k+3) := by rw [pow_add]; omega
    have lt := Nat.pow_lt_pow_left sub (show n ≠ 0 by omega)
    rw [← Nat.pow_mul] at lt
    have big := Nat.pow_le_pow_right (show 0 < 2 by decide) exp
    rw [pow_add,Nat.mul_comm 2 e,pow_mul 2 e 2] at big
    have aux := Nat.mul_le_mul_right (2^(8*n)) (Nat.pow_le_pow_left contra 2)
    exact lt.not_ge (big.trans (aux.trans bound))
  apply binary_interval L (k:=k) _ (by omega) (by rwa [c])
  intro d hd
  obtain ⟨⟨i,rfl⟩,s⟩ := v d hd
  exact ⟨⟨i,0,Or.inl (by simp)⟩,s⟩

theorem full_range (size : 1024 ≤ n) (bound : D^2 * 2^(8*n) ≤ n^n) :
    Realized n D := by
  let k := Nat.log 2 n - 2
  have h : 10 ≤ Nat.log 2 n := by
    have u := Nat.log_mono_right (b:=2) size
    rw [show (1024:ℕ) = 2^10 by decide,Nat.log_pow (by decide : 1 < 2)] at u
    exact u
  have eq : Nat.log 2 n = k + 2 := by unfold k; omega
  have lo := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [eq,pow_add] at lo
  rw [eq,pow_succ,pow_add] at hi
  exact clean_range (k:=k) (by omega) (by omega) (by omega) bound

end
end Presentation.DetRange
