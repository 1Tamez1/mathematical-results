import Constants.Reciprocal

/-! Explicit alphabets for the final three steps. At all higher
deficiencies an ordinary binary choice is sufficient. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def Band (n a e : ℕ) :=
  ∃ (h k : ℕ) (T : ℝ), 0 < h ∧ h*(e+2) ≤ firstWidth n ∧ a*h = 2*k ∧
    0 < T ∧ (n:ℝ) ≤ T^2*(3*k+1) ∧ mass e T ≤ 0.74

lemma band5 (hn : 8192 ≤ n) : Band n 1 3 := by
  refine ⟨2*(n/480),n/480,13,by omega,by unfold firstWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  exact_mod_cast (show n ≤ 13^2*(3*(n/480)+1) by omega)

lemma band4 (hn : 8192 ≤ n) : Band n 2 2 := by
  refine ⟨n/192,n/192,8.1,by omega,by unfold firstWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  have h : (100:ℝ)*n ≤ 6561*(3*↑(n/192:ℕ)+1) := by
    exact_mod_cast (show 100*n ≤ 6561*(3*(n/192)+1) by omega)
  linarith

lemma band3 (hn : 8192 ≤ n) : Band n 8 1 := by
  refine ⟨n/144,4*(n/144),3.5,by omega,by unfold firstWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  have h : (4:ℝ)*n ≤ 49*(3*↑(4*(n/144):ℕ)+1) := by
    exact_mod_cast (show 4*n ≤ 49*(3*(4*(n/144))+1) by omega)
  linarith

lemma band2 (hn : 8192 ≤ n) : Band n 512 0 := by
  refine ⟨n/96,256*(n/96),0.36,by omega,by unfold firstWidth;omega,
    by omega,by norm_num,?_,by norm_num [mass,quad]⟩
  have h : (10000:ℝ)*n ≤ 1296*(3*↑(256*(n/96):ℕ)+1) := by
    exact_mod_cast (show 10000*n ≤ 1296*(3*(256*(n/96))+1) by omega)
  linarith

lemma band_cost (hn : 8192 ≤ n) {S : Finset Nat.Primes} (hs : 25*S.card ≤ 21*n)
    {k : ℕ} {T : ℝ} (t : 0 < T) (sz : (n:ℝ) ≤ T^2*(3*k+1)) (e : ℕ) (hm : mass e T ≤ 0.74) :
    ∑ p ∈ S, (invp p+1/√(3*k+1:ℝ))^(e+2) ≤ 0.74 := by
  apply le_trans _ hm
  apply aggregate hn hs e (by positivity)
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact le_of_sq_le_sq (by rw [mul_pow,sq_sqrt (npos hn).le,sq_sqrt (by positivity)]; exact sz)
    (by positivity)

end
end BD.Optim
