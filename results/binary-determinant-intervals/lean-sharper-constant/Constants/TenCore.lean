import Constants.TenJoint

/-! Finance the new perturbation with 27 orders. The two final amplified
borders are shared with the earlier support proof. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma deficit_bounds (hn : 65536 ≤ n) : 18 ≤ deficit n ∧ 20*(deficit n+17) ≤ n := by
  have cx := (dial_estimates hn).2.2.1
  unfold deficit;omega

theorem reduce (hn : 65536 ≤ n) (h : Sound A n (deficit n)) (hx : Fintype.card X = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 1 ∧ Fintype.card Y ≤ n + deficit n + 17 ∧
        |A.det| ≤ 2^(deficit n-17)*|B.det| := by
  have ⟨gd,hd⟩ := deficit_bounds hn
  let t := deficit n - 3
  have gt : 3+t = deficit n := by unfold t;omega
  have h' : Sound A n (3+t) := gt.symm ▸ h
  obtain ⟨X3,fi3,de3,B3,h3,c3,q3⟩ := Fast.high hn (by omega) h'
  obtain ⟨X2,fi2,de2,B2,h2,c2,q2⟩ := Fast.boost hn (e:=1) (by omega) h3 (by decide)
    (by decide) (Fast.band3 hn) codec_one (by decide) (by decide) (G:=1) (by decide)
  have code : Codec 64 8 := stage8
  obtain ⟨X1,fi1,de1,B1,h1,c1,q1⟩ := Fast.boost hn (e:=0) (by omega) h2 (by decide)
    (by decide) (Fast.band2 hn) code (by decide) (by decide) (G:=13) (by decide)
  refine ⟨X1,fi1,de1,B1,h1,by omega,q3.trans ?_⟩
  rw [show t=deficit n-17+14 by omega,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [q2,q1]
def principal (m : ℕ) := m + deficit m + 17

lemma principal_bound (hm : 65536 ≤ m) : 20*principal m ≤ 21*m := by
  have := (deficit_bounds hm).2
  unfold principal;omega

def Core (n m : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (A : Matrix X X ℤ),
    Sound A m 1 ∧ Fintype.card X ≤ principal m ∧ (M n:ℤ) ≤ |A.det|

def Retains (n m : ℕ) := (2:ℕ)^(deficit m-16)*m^10*M n ≤ M m

theorem core (hm : 65536 ≤ m) (ret : Retains n m) : Core n m := by
  obtain ⟨A,b,nz,df,dm,r,l⟩ := joint hm
  have inv : Aᵀ.det ≠ 0 := by rw [det_transpose];exact nz
  have s : Sound A m (deficit m) :=
    ⟨by simp,b,nz,⟨initial_distance b nz r,initial_distance (fun i j => b j i) inv l⟩,df⟩
  obtain ⟨Y,fi,de,B,h,c,sz⟩ := reduce hm s (Fintype.card_fin _)
  refine ⟨Y,fi,de,B,h,c,?_⟩
  have t : (2:ℤ)^(deficit m-16)*(m:ℤ)^10*(M n:ℤ) ≤ (M m:ℤ) := by
    unfold Retains at ret; exact_mod_cast ret
  have eq : 2*(m:ℤ)^10*(2^(deficit m-17)*|B.det|) =
      (2:ℤ)^(deficit m-16)*(m:ℤ)^10*|B.det| := by
    rw [show (2:ℤ)^(deficit m-16) = 2*2^(deficit m-17) by
      conv_lhs => rw [show deficit m-16=deficit m-17+1 by have := (deficit_bounds hm).1;omega]
      rw [pow_succ']]
    ring
  have u := t.trans (dm.trans (mul_le_mul_of_nonneg_left sz (by positivity)))
  rw [eq] at u
  have mp : 0 < (m:ℤ) := by omega
  exact le_of_mul_le_mul_left u (by positivity)

lemma deficit_le (h : 65536 ≤ m) : (deficit m:ℝ) ≤ 4.58 * √(log (m:ℝ)) + 19 := by
  unfold deficit; push_cast
  linarith only [(dial_estimates h).2.1]

theorem retain27 (hn : 65536 ≤ n) : Retains n (n+27) := by
  have hm : 65536 ≤ n+27 := by omega
  have r : log (↑(n+27:ℕ):ℝ) - log (n+1:ℝ) ≤ 0.001 := by
    rw [←log_div (npos hm).ne' (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have h : (65536:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    push_cast;linarith
  have e : (0:ℝ)<↑(n+27:ℕ) := npos hm
  have t : (2:ℝ)^(deficit (n+27)-16)*(↑(n+27:ℕ):ℝ)^10*(M n:ℝ) ≤ M (n+27) := by
    apply Fast.growth_budget (by omega) (by positivity)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    have cc := mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (deficit (n+27)-16))
    rw [Nat.cast_sub (show 16 ≤ deficit (n+27) by have := (deficit_bounds hm).1;omega)] at cc ⊢
    norm_num only [Nat.cast_ofNat] at cc ⊢
    linarith only [cc,r,base_log hm,root_bound (base_log hm),deficit_le hm]
  unfold Retains;exact_mod_cast t

end
end BD.Optim.Ten
