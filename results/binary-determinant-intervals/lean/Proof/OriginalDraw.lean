import Proof.OriginalPlan

/-! Initial flip, fair-column and distance-row draws with quantitative
success events. There is no conditioning on success in another phase. -/
namespace BD.Original
open Finset Matrix Real Presentation.DetRange
open scoped Classical
noncomputable section

variable {n k : ℕ} {A B : Square n} {H : Fair.Pad (Fin n) k}

def perturb [NeZero n] (h : cutoff ≤ n) (A : Square n) : Draw (Square n) where
  Ω := Flip.Table n
  law := Flip.model (Flip.rate h) n
  out := Flip.draw A

def First [NeZero n] (B : Square n) := Binary B ∧ Flip.success B

lemma perturb_bound [NeZero n] (h : cutoff ≤ n) (b : Binary A) (d : A.det = (M n:ℤ)) :
    exp (-3*Flip.clock n)/4 ≤ (perturb h A).prob First :=
  (Flip.success_probability h b d).trans (Law.prob_mono _ fun w ok => ⟨Flip.binary b w,ok⟩)

def columns (B : Square n) (k : ℕ) : Draw (Fair.Pad (Fin n) k) :=
  Draw.sample (fun w : Fin n → Fin k → Bool => start B (Fair.columns w))

def Second (B : Square n) (H : Fair.Pad (Fin n) k) :=
  Binary H ∧ Fair.ready H ∧ H.det = B.det ∧
  PrimRows H (topSet (Fin n) (Fin k)) ∧
  FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) Flip.L

theorem columns_bound [NeZero n] (p : Plan n k) (s : First B) :
    1/2 ≤ (columns B k).prob (Second B) := by
  obtain ⟨b,short,nz,df,_⟩ := s
  have h := p.initial
  have len := p.many
  unfold Fair.width at len
  have a := Fair.prim_miss (Y:=Fin k) b nz df (by rw [Fintype.card_fin]; omega)
  have f := Fair.flagged_bound h p.range.small b
  have r : (Fintype.card (Fin n):ℝ)^2 * exp (-(Fintype.card (Fin k):ℝ)/16) ≤
      exp (-log n) := by
    rw [Fintype.card_fin,Fintype.card_fin,←exp_log (Flip.real_pos h),←exp_nat_mul,←exp_add,exp_le_exp]
    rw [exp_log (Flip.real_pos h)]
    have u : 128*log n ≤ (Flip.K n:ℝ) := Nat.le_ceil _
    have le : 16*((Flip.K n:ℝ) + Flip.C + 1) ≤ k := by exact_mod_cast len
    push_cast
    linarith [Flip.log4 h,Nat.cast_nonneg (α:=ℝ) Flip.C]
  have z : exp (-log n) + exp (-log n) ≤ 1/2 := by
    rw [exp_neg,exp_log (Flip.real_pos h)]
    have u : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := Flip.size h; omega)
    have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) u
    rw [one_div] at v
    linarith
  have bad : (columns B k).prob (fun H => ¬Second B H) ≤ 1/2 := by
    rw [columns,Draw.sample_prob]
    apply le_trans _ (((pr_or _ _).trans (add_le_add (a.trans r) f)).trans z)
    apply pr_mono
    intro w lose
    by_contra! no
    apply lose
    exact ⟨binary_blocks b (Fair.columns_bit _) binary_zero binary_one,
      fun i => start_bot _ _ (bot_right i),start_det _,no.1,Fair.transfer_short short no.2⟩
  rw [Draw.compl] at bad
  linarith

local instance picksFintype {Ω : Type} [Fintype Ω] [DecidableEq Ω] :
    Fintype (Distance.Picks Ω) := inferInstance

def rows (H : Fair.Pad (Fin n) k) : Draw (Fair.Pad (Fin n) k) :=
  Draw.sample (fun w : Distance.SeedsD (Fin n) k => Distance.run H w k)

def Third (n k : ℕ) (G : Fair.Pad (Fin n) k) :=
  Binary G ∧ G.det ≠ 0 ∧ deficiency G 240 ∧
    (M n:ℤ) ≤ (n:ℤ)^Distance.exponent * |G.det|

theorem rows_bound [NeZero n] (p : Plan n k) (s : First B) (v : Second B H) :
    1/2 ≤ (rows H).prob (Third n k) := by
  obtain ⟨b,u,det,prim,short⟩ := v
  have nz := det.trans_ne s.2.2.1
  have bad : (rows H).prob (fun G => ¬Third n k G) ≤ 1/2 := by
    rw [rows,Draw.sample_prob]
    apply le_trans _ (Distance.conditioned_bound p.range b u nz prim short)
    apply pr_mono
    intro w fail ok
    apply fail
    have vol := Distance.real_volume u nz w
    have ne : (Distance.run H w k).det ≠ 0 := by
      intro e
      rw [e,abs_zero,mul_zero] at vol
      exact (abs_pos.mpr nz).not_ge vol
    rw [det] at vol
    exact ⟨Distance.run_binary b w le_rfl,ne,ok,p.gain s.2 vol⟩
  rw [Draw.compl] at bad
  linarith

end
end BD.Original
