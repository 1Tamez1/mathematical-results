import Constants.CashBand

/-! The mean absolute value of a real affine functional on the bit cube
dominates any specified value times the exact majority influence. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def Form (f : (X → Bool) → ℝ) :=
  ∃ (c : ℝ) (u : X → ℝ), ∀ w, f w = c+∑ i, u i * (token (w i):ℝ)

def join (v : X → Bool) (b : Bool) : X ⊕ Unit → Bool :=
  Sum.elim (fun i => (v i == b)) (fun _ => b)

def splitCube (X : Type) : ((X → Bool) × Bool) ≃ (X ⊕ Unit → Bool) where
  toFun z := join z.1 z.2
  invFun v := (fun i => v (.inl i) == v (.inr ()),v (.inr ()))
  left_inv := by
    rintro ⟨v,b⟩
    refine Prod.ext (funext fun i => ?_) rfl
    change ((v i == b) == b) = v i
    cases b <;> cases v i <;> rfl
  right_inv := by
    intro w
    funext j
    rcases j with i|u
    · change ((w (.inl i) == w (.inr ())) == w (.inr ())) = w (.inl i)
      cases w (.inl i) <;> cases w (.inr ()) <;> rfl
    cases u;rfl

lemma spin_identity (a b : Bool) :
    spin (a == b) = spin b * (2*(token a:ℝ)-1) := by
  cases a <;> cases b <;> norm_num [spin,token]

def weights (c : ℝ) (u : X → ℝ) : X ⊕ Unit → ℝ :=
  Sum.elim (fun i => u i/2) (fun _ => c+(∑ i, u i)/2)

lemma weighted (c : ℝ) (u : X → ℝ) (v : X → Bool) (b : Bool) :
    weights c u ⬝ᵥ (spin ∘ join v b) =
      spin b * (c+∑ i, u i * (token (v i):ℝ)) := by
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)]
  simp only [weights,Function.comp_apply,join,Sum.elim_inl,Sum.elim_inr,spin_identity]
  have e : ∑ i, u i/2 * (spin b * (2*(token (v i):ℝ)-1)) =
      spin b*(∑ i, u i*(token (v i):ℝ)) - spin b*(∑ i, u i)/2 := by
    rw [mul_sum,mul_sum,Finset.sum_div,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [e];ring

lemma mean_abs (f : (X → Bool) → ℝ) (aff : Form f) (v : X → Bool) :
    influence (Fintype.card X+1)*|f v| ≤ 𝔼 w, |f w| := by
  obtain ⟨c,u,h⟩ := aff
  let a := weights c u
  have cmp (b : Bool) : influence (Fintype.card X+1)*(spin b*f v) ≤ 𝔼 w, |f w| := by
    have e : (𝔼 z : X ⊕ Unit → Bool, |a ⬝ᵥ (spin ∘ z)|) = 𝔼 w, |f w| := by
      have g : (𝔼 p : (X → Bool) × Bool, |f p.1|) = 𝔼 w, |f w| := by
        rw [avg_prod];simp
      rw [←g];symm
      apply Fintype.expect_equiv (splitCube X)
      rintro ⟨w,z⟩
      change |f w| = |weights c u ⬝ᵥ (spin ∘ join w z)|
      rw [weighted,←h,abs_mul]
      cases z <;> simp [spin]
    have t := majorant (join v b) a
    rw [e,Fintype.card_sum,Fintype.card_unit] at t
    rw [show a ⬝ᵥ (spin ∘ join v b) = spin b * f v by rw [h];exact weighted _ _ _ _] at t
    exact t
  rcases le_total 0 (f v) with h|h
  · simpa only [spin,↓reduceIte,one_mul,abs_of_nonneg h] using cmp true
  simpa only [spin,Bool.false_eq_true,↓reduceIte,neg_mul,one_mul,abs_of_nonpos h] using cmp false

lemma influence_pos (d : ℕ) : 0 < influence (d+1) := by
  rw [influence,voteMass]
  exact div_pos (by exact_mod_cast Nat.choose_pos (by omega)) (by positivity)

end
end BD.Optim.Amplify
