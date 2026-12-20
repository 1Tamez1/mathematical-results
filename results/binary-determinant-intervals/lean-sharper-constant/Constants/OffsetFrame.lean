import Constants.Offsets
import Constants.Price

/-! Discrepancy transfer, in a form shared by both branches. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
open Discrepancy

theorem Frame.shared {H L : ℕ} (frame : Frame (M n) m) (cost : Modest m H)
    (bank : Codec H L) : Covers n (m+2+2*L) := by
  obtain ⟨Y,fi,de,B,i,j,sz,b,pr,dt⟩ := frame
  obtain ⟨U,det,bits,e⟩ := completion_data (j:=j) pr b
  rw [←e] at dt
  have pos : 0 < (M n:ℤ) := by exact_mod_cast M_pos n
  have nz : U⁻¹ j i ≠ 0 := abs_pos.mp (pos.trans_le dt)
  have dn : (offset U).det = 1 := by rw [offset,det_fromBlocks_zero₁₂,det,det_one,one_mul]
  obtain ⟨p,hp,pb⟩ := shorten det nz (d:=1) (by rw [abs_one];omega) bits sz cost
  intro d hd
  obtain ⟨q,hq,qb⟩ := shorten det nz (d:=d) (by rw [Int.abs_natCast];omega) bits sz cost
  apply packed_drives (final_labels (bit_out bits) bank pb qb) (aug_drives dn hp hq)
  rw [Fintype.card_sum,Fintype.card_unit,two_cost,Fintype.card_sum,Fintype.card_unit];omega

def spreadHeight (m : ℕ) := ⌈√((m:ℝ)*log (2*(m+1:ℝ))/8)⌉₊+1

lemma spread_cost (p : 0 < m) : Modest m (spreadHeight m) := by
  refine ⟨p,Nat.succ_pos _,?_⟩
  let z := (m:ℝ)*log (2*(m+1:ℝ))/8
  have l := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m] : (1:ℝ) ≤ 2*(m+1:ℝ))
  have g : 0 ≤ z := by unfold z;positivity
  have t : 2*√z < 2*(spreadHeight m:ℝ)-1 := by
    change 2*√z < 2*(↑(⌈√z⌉₊+1:ℕ):ℝ)-1
    push_cast;linarith [Nat.le_ceil (√z)]
  have w := pow_lt_pow_left₀ t (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,sq_sqrt g] at w
  unfold z at w;linarith

lemma priced_round {H i : ℕ} (hm : 0 < m) (p : 0 < H)
    (t : (m:ℝ)*Flex.high8 (2*(m+1)) i < 2*(2*(H:ℝ)-1)^2) : Modest m H := by
  have l := Flex.high8_ok i (show 0 < 2*(m+1) by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at l
  exact ⟨hm,p,(mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans_lt t⟩

lemma spread_height_bound (hm : 8192 ≤ m) :
    (spreadHeight m:ℝ)^2 ≤ (m:ℝ)*log (m:ℝ)/6 := by
  have p : 0 < (m:ℝ) := by positivity
  have l := ln9 hm
  have u : log (2*(m+1:ℝ)) ≤ log (m:ℝ)+0.7 := by
    rw [log_mul (by norm_num) (by positivity)]
    have r := log_le_sub_one_of_pos (by positivity : 0 < (m+1:ℝ)/m)
    rw [log_div (by positivity) p.ne'] at r
    have e : (m+1:ℝ)/m ≤ 1.001 :=
      (div_le_iff₀ p).mpr (by linarith [show (8192:ℝ)≤m by exact_mod_cast hm])
    linarith [log_two_lt_d9]
  let z := (m:ℝ)*log (2*(m+1:ℝ))/8
  have v := log_nonneg (by linarith : (1:ℝ)≤2*(m+1:ℝ))
  have g : 0 ≤ z := by unfold z;positivity
  have cz : (spreadHeight m:ℝ) ≤ √z+2 := by
    change (↑(⌈√z⌉₊+1:ℕ):ℝ) ≤ √z+2
    push_cast;linarith [Nat.ceil_lt_add_one (sqrt_nonneg z)]
  apply (pow_le_pow_left₀ (by positivity) cz 2).trans
  have small : 4*√z ≤ z/10+40 := by nlinarith only [sq_nonneg (√z-20),sq_sqrt g]
  rw [add_sq,sq_sqrt g]
  unfold z at small ⊢
  linarith only [small,mul_le_mul_of_nonneg_left u p.le, mul_le_mul_of_nonneg_left l p.le,
    show (8192:ℝ)≤m by exact_mod_cast hm]

end
end BD.Optim
