import Constants.FastPrime

/-! From defect four upwards an ordinary pair of bit lines suffices.
Only the two final steps have a nontrivial encoding. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m a d n s : ℕ} {A : Matrix X X ℤ}

def Band (n a e : ℕ) :=
  ∃ (h k : ℕ) (T : ℝ), 0 < h ∧ h*(e+2) ≤ protectedWidth n ∧ a*h = 2*k ∧
    0 < T ∧ (n:ℝ) ≤ T^2*(3*k+1) ∧ mass e T ≤ 0.74

lemma band4 (hn : 65536 ≤ n) : Band n 1 2 := by
  refine ⟨2*(n/256),n/256,10,by omega,by unfold protectedWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  exact_mod_cast (show n ≤ 10^2*(3*(n/256)+1) by omega)

lemma band3 (hn : 65536 ≤ n) : Band n 2 1 := by
  refine ⟨n/96,n/96,5.7,by omega,by unfold protectedWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  have h : (100:ℝ)*n ≤ 3249*(3*↑(n/96:ℕ)+1) := by
    exact_mod_cast (show 100*n ≤ 3249*(3*(n/96)+1) by omega)
  linarith

lemma band2 (hn : 65536 ≤ n) : Band n 112 0 := by
  refine ⟨n/64,56*(n/64),0.62,by omega,by unfold protectedWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  have h : (10000:ℝ)*n ≤ 3844*(3*↑(56*(n/64):ℕ)+1) := by
    exact_mod_cast (show 10000*n ≤ 3844*(3*(56*(n/64))+1) by omega)
  linarith

lemma band_cost (hn : 65536 ≤ n) {S : Finset Nat.Primes} (hs : 40*S.card ≤ 21*n)
    {k : ℕ} {T : ℝ} (t : 0 < T) (sz : (n:ℝ) ≤ T^2*(3*k+1)) (e : ℕ) (hm : mass e T ≤ 0.74) :
    ∑ p ∈ S, (invp p+1/√(3*k+1:ℝ))^(e+2) ≤ 0.74 := by
  apply le_trans _ hm
  apply aggregate hn hs e (by positivity)
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact le_of_sq_le_sq (by rw [mul_pow,sq_sqrt (npos hn).le,sq_sqrt (by positivity)]; exact sz)
    (by positivity)

end
end BD.Optim.Fast
