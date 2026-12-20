import Constants.AmplifyList

/-! Round up at each of the three scalar convex combinations. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {a b c t y i : ℕ} {s : List ℕ}

def roundMix (a b l u : ℕ) := DP.cup ((b-a)*l+a*u) b

theorem mix_ge {l u : ℕ} {x y : ℝ} (p : 0 < b) (le : a ≤ b)
    (low : x ≤ l) (high : y ≤ u) : blend (a/(b:ℝ)) x y ≤ roundMix a b l u := by
  have v : 0 < (b:ℝ) := by exact_mod_cast p
  apply le_trans (blend_inc (by positivity)
    ((div_le_iff₀ v).mpr (by rw [one_mul];exact_mod_cast le)) low high)
  have pay := DP.cup_bound ((b-a)*l+a*u) p
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le] at pay
  unfold blend roundMix
  field_simp
  linarith only [pay]

def den (a d : ℕ) := 100^d*net a
def numer (a d : ℕ) := min (den a d) ((100-min a 49)^d*100)
def central (d : ℕ) :=
  Nat.factorial d / (Nat.factorial (d/2)*Nat.factorial (d-d/2))

lemma den_pos (a d : ℕ) : 0 < den a d := Nat.mul_pos (by positivity) (net_pos _)
lemma central_eq (d : ℕ) : central d = middleSize d :=
  (Nat.choose_eq_factorial_div_factorial (Nat.div_le_self _ 2)).symm

lemma ratio (a d : ℕ) : secondRisk (percent a) d = (numer a d:ℝ)/den a d := by
  have pd : 0 < (den a d:ℝ) := by exact_mod_cast den_pos a d
  have pn : 0 < (net a:ℝ) := by exact_mod_cast net_pos a
  have left : 1-(percent a).a = (↑(100-min a 49:ℕ):ℝ)/100 := by
    rw [Nat.cast_sub (by omega : min a 49 ≤ 100)]
    unfold percent;dsimp only;push_cast;ring
  rw [secondRisk,net_eq,left,numer,Nat.cast_min,←min_div_div_right pd.le,div_self pd.ne']
  congr 1
  unfold den
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [div_pow]
  field_simp

def renew (a d l m h : ℕ) :=
  let b := den a d
  let c := numer a d
  roundMix 1 (central d) (roundMix c b l m) (roundMix c b m h)

lemma renew_ge {l m h : ℕ} {f : ℕ → ℝ} (a : ℕ) (hd : 1 ≤ d)
    (p : f (d-1) ≤ l) (q : f d ≤ m) (u : f (d+1) ≤ h) :
    rewind (percent a) f d ≤ (renew a d l m h:ℝ) := by
  rw [rewind_pos _ _ hd,firstRisk,ratio,renew,central_eq]
  have b : numer a d ≤ den a d := min_le_left _ _
  simpa only [Nat.cast_one] using (mix_ge (middle_pos d) (show 1 ≤ middleSize d from middle_pos d)
    (mix_ge (den_pos _ _) b p q) (mix_ge (den_pos _ _) b q u))

end
end BD.Optim.Amplify
