import Constants.Bands
import Constants.Effective

/-! Small witnesses for a finite set of arithmetic inequalities. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

theorem odd_range (d : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), Fintype.card Y = 2*d+1 ∧
      RangeAt Y (-(Nat.fib (2*d):ℤ)) (Nat.fib (2*d+1)) := by
  induction d with
  | zero => exact ⟨Unit,inferInstance,inferInstance,by simp,
      by simpa using Presentation.DetRange.start⟩
  | succ d ih =>
    obtain ⟨Y,fi,de,hc,h⟩ := ih
    refine ⟨(Y ⊕ Unit) ⊕ Unit,inferInstance,inferInstance,by simp [hc];omega,?_⟩
    rw [Nat.mul_succ,show 2*d+2+1=2*d+1+2 by omega,@Nat.fib_add_two (2*d+1),
      show 2*d+1+1=2*d+2 by omega,Nat.fib_add_two,Nat.cast_add,Nat.cast_add]
    have r := h.grow (s:=(Nat.fib (2*d+1):ℤ)) (g:=-((Nat.fib (2*d+1):ℤ)+Nat.fib (2*d)))
      (k:=Nat.fib (2*d+1)) (by omega) le_rfl (by omega)
    exact r.grow le_rfl (by omega) (by omega)

theorem odd_codec {H d : ℕ} (a : H ≤ Nat.fib (2*d)+1)
    (b : H ≤ Nat.fib (2*d+1)) : Codec H (2*d+1) := by
  obtain ⟨Y,fi,de,sz,r⟩ := odd_range d
  exact codec_from_range r (by omega) (by omega) (by omega) (by omega) sz

variable {n m k d : ℕ}

theorem short_radices (L : List ℕ)
    (valid : ∀ q ∈ L, (∃ i j : ℕ, q = 2^i * 12^j ∨ q = 3 * (2^i * 12^j)) ∧ q ≤ 2^k)
    (budget : cost L + 3 + 2*k ≤ m)
    (test : (n+1)^(n+1) < volume L ^ 2 * 2^(2*n)) : Covers n m := by
  intro t ht
  apply binary_interval L valid budget
  by_contra! h
  exact (not_le_of_gt test) ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (h.trans ht) 2)).trans (normalized_squared _))

theorem log_pad {lo i : ℕ} {c : ℝ} (p : 0 ≤ c) (a : 1 ≤ lo) (l : lo ≤ n)
    (pay : (m:ℝ) ≤ lo + c*lowlog lo i) (h : Covers n m) : Covers n (n+added c n) := by
  apply h.pad
  rw [←Nat.cast_le (α:=ℝ), Nat.cast_add]
  apply pay.trans
  exact add_le_add (by exact_mod_cast l)
    ((mul_le_mul_of_nonneg_left ((lowlog_ok i a).trans
      (log_le_log (by positivity) (by exact_mod_cast l))) p).trans (Nat.le_ceil _))

end
end BD.Optim.Flex
