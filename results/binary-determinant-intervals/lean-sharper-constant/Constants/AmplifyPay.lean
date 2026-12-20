import Constants.BlendList

/-! Finance the rank reduction with the growth of the enlarged determinants.
The inequalities involving long schedules are ordinary natural-number tests. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {a b c t y i : ℕ} {s : List ℕ}
variable {W P G : ℕ}

lemma potential_last (p : Path C l) (N : ℕ) (A : Matrix X X ℤ) :
    potential N C A (terminal l) = (exposure A C 1 l:ℝ) := by
  have v := back_valid (by decide : 1 ≤ 1) (fun i hi => (p i hi).1)
  have f (j : ℕ) : terminal l j 0 = 0 := by
    simp [terminal,panel,(v j).first 0 (by decide)]
  rw [potential_alt]
  simp only [ticket,f,sub_zero,totalPrice,sum_const_zero,mul_zero,add_zero,zero_add]
  simp [exposure,terminal]

def retained (N C : ℕ) (l : List Rule) := scoreBase - reserve N C 1 l
def offered (N C : ℕ) (l : List Rule) (s : List ℕ) (t : ℕ) := scoreBase - admission N C l s t

structure Solvent (N C : ℕ) (l : List Rule) (s : List ℕ) (t W P G : ℕ) : Prop where
  allow : admission N C l s t < scoreBase
  funded : reserve N C 1 l < scoreBase
  pay : P * retained N C l * 102400^s.length ≤ G*strength s*W^s.length*offered N C l s t

instance (N C : ℕ) (l : List Rule) (s : List ℕ) (t W P G : ℕ) :
    Decidable (Solvent N C l s t W P G) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.1,h.2,h.3⟩⟩

lemma Solvent.price (h : Solvent N C l s t W P G) :
    (P:ℝ)*((scoreBase:ℝ)-reserve N C 1 l) ≤
      (G:ℝ)*strength s*((W:ℝ)/1024/100)^s.length*((scoreBase:ℝ)-admission N C l s t) := by
  have raw := (Nat.cast_le (α:=ℝ)).mpr h.pay
  unfold retained offered at raw
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.funded.le,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.allow.le] at raw
  rw [div_div,div_pow]
  norm_num only [one_mul,mul_one,Nat.cast_ofNat] at raw ⊢
  field_simp
  linarith only [raw]

lemma close {a b k x y p g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hx : 0 < x)
    (credit : p*x ≤ g*k*y) (result : k*(a*y) ≤ b*x) : p*a ≤ g*b := by
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right credit ha,mul_le_mul_of_nonneg_left result hg]

theorem amplified_start (p : Path C l) (ht : 1 ≤ t) (h : Solvent N C l s t W P G)
    (b : Binary A) (nz : A.det ≠ 0) (df : deficiency A t)
    (size : 99 ≤ Fintype.card X) (hn : Fintype.card X+s.length ≤ N)
    (hh : 0 < W) (mg : (W:ℝ)/1024 ≤ growth (Fintype.card X)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y = Fintype.card X+s.length ∧ Binary B ∧ B.det ≠ 0 ∧
      exposure B C 1 l + reserve N C 1 l < scoreBase ∧
      (P:ℤ)*|A.det| ≤ (G:ℤ)*|B.det| := by
  let X0 := (scoreBase:ℝ)-reserve N C 1 l
  let Y0 := (scoreBase:ℝ)-admission N C l s t
  have x0 : 0 < X0 := sub_pos.mpr (by exact_mod_cast h.funded)
  have y0 : 0 < Y0 := sub_pos.mpr (by exact_mod_cast h.allow)
  have start : Y0 ≤ X0-potential N C A (priceFor (terminal l) s) := by
    unfold X0 Y0;linarith only [admission_bound p ht s b (by omega : Fintype.card X ≤ N) df]
  obtain ⟨Z,fz,dz,B,sz,bb,nb,ob,gb⟩ := amplify s (terminal_fair p) b nz size hn
    (by positivity) mg (sub_pos.mp (y0.trans_le start))
  rw [potential_last p] at ob gb
  have worth : exposure B C 1 l + reserve N C 1 l < scoreBase := by
    unfold X0 at ob
    exact_mod_cast lt_sub_iff_add_lt.mp ob
  refine ⟨Z,fz,dz,B,sz,bb,nb,worth,?_⟩
  have credit : (P:ℝ)*X0 ≤ (G:ℝ)*((strength s:ℝ)*((W:ℝ)/1024/100)^s.length)*Y0 := by
    rw [←mul_assoc];exact h.price
  have step := gb.trans (mul_le_mul_of_nonneg_left
    (sub_le_self X0 (Nat.cast_nonneg _)) (volume_pos nb).le)
  have cmp := close (volume_pos nz).le (Nat.cast_nonneg G) x0 credit
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left start (volume_pos nz).le)
      (by positivity)).trans step)
  unfold volume at cmp
  exact_mod_cast cmp

end
end BD.Optim.Amplify
