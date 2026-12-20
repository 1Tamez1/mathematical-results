import Constants.Tight
import Constants.AmpleBand

/-! Compact lifts and the final two rows, with no offset pivot. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {m H R : ℕ}
variable {A : Matrix X X ℤ} {s : X} {d : ℤ} {n W G D L : ℕ}

lemma tight_price {B i : ℕ} (hm : 0 < m) (test : Density m R B)
    (t : (m:ℝ)*Flex.high8 (2*m*B) i < 2*(2*(H:ℝ)+1)^2) : Tight m H := by
  have b := test.2.1
  have l := Flex.high8_ok i (show 0 < 2*m*B by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at l
  exact ⟨R,B,hm,test,(mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans_lt t⟩

theorem tight_lift (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (y : X → ℤ) (h : Tight m H) :
    ∃ x : X → ℤ, ∀ i, |(y-translateRow Aᵀ x) i| ≤ (H:ℤ) := by
  obtain ⟨α,act⟩ := real_coeffs A nz y
  obtain ⟨x,_,u⟩ := tight_round α A (fun i j => Or.inr (b i j)) size size h
  refine ⟨x,fun i => ?_⟩
  have eq : ∑ j, ((x j:ℝ)-α j)*(A i j:ℝ) = -(((y-translateRow Aᵀ x) i:ℤ):ℝ) := by
    rw [Pi.sub_apply,translate_entry,Int.cast_sub,Int.cast_sum,neg_sub,←act i,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [sub_mul,Int.cast_mul,transpose_apply]
  have e := u i
  rw [eq,abs_neg,←Int.cast_abs,←Int.cast_natCast,←Int.cast_one,←Int.cast_add] at e
  exact Int.le_of_lt_add_one (by exact_mod_cast e)

theorem tight_row {z : X → ℤ} (nz : z s ≠ 0) (hd : |d| ≤ (W:ℤ)*|z s|)
    (dir : ∀ y, |∑ i, z i*bitsAt A y i| ≤ 1)
    (b : ∀ i, i ≠ s → ∀ j, Bit (A i j)) (size : Fintype.card X ≤ m) (h : Tight m H) :
    ∃ c : X → ℤ, c s = d ∧ ∀ j, |translateRow A c j| ≤ (H:ℤ)+W := by
  obtain ⟨α,eq,v⟩ := linear_row nz hd dir
  have bb (j i : X) : (∃ d : ℤ, α i = d) ∨ Bit (Aᵀ j i) := by
    by_cases e : i=s
    · exact Or.inl ⟨d,e.symm ▸ eq⟩
    exact Or.inr (b i e j)
  obtain ⟨c,fix,small⟩ := tight_round α Aᵀ bb size size h
  refine ⟨c,fix _ _ eq,fun j => ?_⟩
  let T := ∑ i, α i*(A i j:ℝ)
  have old : |T| ≤ (W:ℝ) := v (.inl j)
  have u : |(translateRow A c j:ℝ)-T| < (H:ℝ)+1 := by
    unfold T
    rw [translate_entry,Int.cast_sum,←sum_sub_distrib]
    simp only [Int.cast_mul]
    simpa only [transpose_apply,sub_mul] using small j
  have r : |(translateRow A c j:ℝ)| < (H:ℝ)+W+1 := by
    rw [abs_lt];constructor <;> linarith [(abs_lt.mp u).1,(abs_lt.mp u).2,(abs_le.mp old).1,(abs_le.mp old).2]
  exact Int.le_of_lt_add_one (by exact_mod_cast r)

theorem tight_gain (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (big : (D:ℤ) ≤ 2*H*|A.det|) (one : 1 ≤ H) (h : Tight m H) (code : Codec H L) :
    Ample D (m+1+L) := by
  obtain ⟨y,hy⟩ := crt_lift nz
  obtain ⟨x,bx⟩ := tight_lift size b nz y h
  let v := y-translateRow Aᵀ x
  let B := BD.start A (col1 v)
  have pr := start_prim (col1 v) ((hy.shift x).full nz df)
  let j : X ⊕ Unit := Sum.inr ()
  have e : topSet X Unit = univ.erase j := by
    ext (i|u) <;> simp [j]
  rw [e] at pr
  have dt : (D:ℤ) ≤ 2*H*|cof B j j| := by
    have a : B j = pick j := start_bot (col1 v) _ (bot_right _)
    rw [cof,←a,updateRow_eq_self,start_det]
    exact big
  have hp : (1:ℤ) ≤ H := by exact_mod_cast one
  apply (bank_gain (primitive_iff_completion.mp pr) _ _ code dt).pad
  · rw [Fintype.card_sum,Fintype.card_unit];omega
  · rintro (i|u)
    · exact bx i
    exact (by change |(1 : Matrix Unit Unit ℤ) u ()| ≤ _;simp [hp])
  rintro (i|u) (l|w) t
  · exact b _ _
  · exact (t (by cases w;rfl)).elim
  · exact zero_bit
  exact binary_one u w


theorem tight_use (large : Ample D m) (bound : M n ≤ W*D) (cost : Tight m H)
    (spare : H+W ≤ G) (bank : Codec G L) : BD.Optim.Covers n (m+1+2*L) := by
  obtain ⟨Y,fi,de,B,i,r,sz,b,pr,br,dt⟩ := large
  obtain ⟨y,e⟩ := pr
  let U := B.updateRow i y
  have det : U.det=1 := e
  have bits : ∀ l, l≠i → ∀ j, Bit (U l j) := by
    intro l h j;unfold U;rw [updateRow_ne h];exact b _ _
  obtain ⟨z,eq,dir⟩ := powered (s:=i) det br
  have e' : z i = (B.updateRow i r).det := by rw [eq];unfold U;rw [updateRow_idem]
  rw [←e'] at dt
  have cmp : (M n:ℤ) ≤ W*|z i| :=
    (show (M n:ℤ) ≤ W*(D:ℤ) by exact_mod_cast bound).trans
      (mul_le_mul_of_nonneg_left dt (by positivity))
  have pos : 0 < (M n:ℤ) := by exact_mod_cast M_pos n
  have nz : z i ≠ 0 := by intro h;rw [h,abs_zero,mul_zero] at cmp;omega
  obtain ⟨p,hp,pb⟩ := tight_row nz (W:=W) (d:=1) (by rw [abs_one];omega) dir bits sz cost
  intro d hd
  obtain ⟨q,hq,qb⟩ := tight_row nz (W:=W) (d:=d)
    (by rw [Int.abs_natCast];omega) dir bits sz cost
  apply packed_drives (final_labels bits bank
    (fun j => (pb j).trans (by omega)) (fun j => (qb j).trans (by omega))) (aug_drives det hp hq)
  rw [Fintype.card_sum,Fintype.card_unit,two_cost];omega

end
end BD.Optim.Discrepancy
