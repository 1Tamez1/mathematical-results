import Proof.Fresh
import Proof.FlipScale

/-! The two requirements on the initial rectangular frame
hold simultaneously for the exact width used in Appendix B of the paper. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Field K]
    {A : Matrix X X ℤ} {P : Finset X} {m L n k : ℕ}

def embed (K X Y : Type) [Field K] : (X → K) →ₗ[K] (X ⊕ Y → K) where
  toFun v := Sum.elim v 0
  map_add' _ _ := by ext (j|j) <;> simp
  map_smul' _ _ := by ext (j|j) <;> simp

lemma transfer_short {w : X → Y → Bool} (h : FewShort A P m L) (ok : ¬ flagged A m w) :
    FewShort (start A (columns w)) (topSet X Y) m L := by
  intro p
  let K := PF p
  apply lt_of_le_of_lt _ (h p)
  apply le_trans _ (finrank_map_le (embed K X Y) _)
  apply finrank_mono
  apply span_le.mpr
  rintro v ⟨rel,small⟩
  have z (j : Y) : v (Sum.inr j) = 0 := by
    by_contra e
    exact ok ⟨supp v,small,⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩,some p,hidden_support rel⟩
  let u := fun i : X => v (Sum.inl i)
  have size : (supp u).card ≤ (supp v).card := by
    apply card_le_card_of_injOn Sum.inl
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact Sum.inl_injective.injOn
  have eq : relation K A P u := by
    intro i _
    have q := rel _ (top_left i)
    rw [dotProduct,Fintype.sum_sum_type] at q
    simp only [z,mul_zero,sum_const_zero,add_zero] at q
    exact q
  exact ⟨u,subset_span ⟨eq,size.trans_lt small⟩,by ext (j|j) <;> simp [embed,u,z]⟩

lemma pieces_bound {Ω : Type} [Fintype Ω] {g : Finset X → Ω → Prop} {a : ℝ}
    (h : cutoff ≤ n) (sz : n ≤ Fintype.card X) (sx : Fintype.card X ≤ 2*n)
    (ha : 0 ≤ a) (b : ∀ s, s.card < Flip.m n → pr (g s) ≤ a) :
    pr (fun w => ∃ s, s.card < Flip.m n ∧ g s w) ≤ exp ((n:ℝ)/100) * a := by
  let G (j : ℕ) (w : Ω) := ∃ s ∈ (univ : Finset X).powersetCard j, g s w
  have size := Flip.size h
  have mn : Flip.m n ≤ n := by unfold Flip.m; omega
  apply le_trans (b:=pr (fun w => ∃ j ∈ range (Flip.m n), G j w))
  · apply pr_mono
    rintro w ⟨s,hs,t⟩
    exact ⟨_,mem_range.mpr hs,s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,t⟩
  apply le_trans (pr_index _ (a:=exp ((n:ℝ)/200)*a) ?_)
  · rw [card_range,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ha
    have d : (Flip.m n:ℝ) ≤ exp (log n) := by
      rw [exp_log (Flip.real_pos h)]; exact_mod_cast mn
    apply (times_exp (by positivity) (exp_pos _).le d le_rfl).trans
    rw [exp_le_exp]; linarith [log_at_scale h,Flip.log4 h]
  intro j hj
  have bnd : j < Flip.m n := mem_range.mp hj
  apply le_trans (pr_index _ (a:=a) (fun s hs => b s ((mem_powersetCard.mp hs).2.trans_lt bnd)))
  apply mul_le_mul_of_nonneg_right _ ha
  rw [card_powersetCard,card_univ]
  apply (choose_weight (bnd.le.trans (mn.trans sz))).trans
  rw [exp_le_exp]
  have u : 10000*(j:ℝ) ≤ n := by exact_mod_cast (show 10000*j ≤ n by unfold Flip.m at bnd; omega)
  have v : (Fintype.card X:ℝ) ≤ 2*n := by exact_mod_cast sx
  linarith

lemma flagged_bound {A : Matrix (Fin n) (Fin n) ℤ} (h : cutoff ≤ n)
    (hk : k ≤ n) (b : Binary A) :
    pr (fun w : Fin n → Fin k → Bool => flagged A (Flip.m n) w) ≤ exp (-log n) := by
  let Z := Fin n ⊕ Fin k
  let N := Fintype.card Z
  have eq : N = n+k := by simp [N,Z]
  have sz : n ≤ Fintype.card Z := by change n ≤ N; omega
  have sx : Fintype.card Z ≤ 2*n := by change N ≤ 2*n; omega
  let G (e : slots N) (w : Fin n → Fin k → Bool) :=
    ∃ S : Finset Z, S.card < Flip.m n ∧ ∃ R : Finset Z, R.card < Flip.m n ∧ probe A S R e w
  apply le_trans (b:=pr (fun w => ∃ e, G e w))
  · apply pr_mono
    intro w hw
    obtain ⟨S,hS,R,hR,e,u⟩ := detect b hw
    exact ⟨e,S,hS,R,hR.trans_lt hS,u⟩
  apply le_trans (pr_all_index (a:=exp ((n:ℝ)/100) * (exp ((n:ℝ)/100) * exp (-(n:ℝ)/4))) ?_)
  · have c : (Fintype.card (slots N):ℝ) ≤ exp (3*log n) := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (Flip.real_pos h)]
      have a : N ≤ 2*n := by omega
      have d : 5 ≤ n := by have := Flip.size h; omega
      have p := Nat.mul_le_mul a a
      have q := Nat.mul_le_mul_right (n^2) d
      have t : N*N+1 ≤ n^3 := by nlinarith
      simp only [slots,Fintype.card_fin]; exact_mod_cast t
    rw [←exp_add,←exp_add]
    apply (times_exp (by positivity) (exp_pos _).le c le_rfl).trans
    rw [exp_le_exp]; linarith [log_at_scale h,Flip.log4 h]
  intro e
  apply pieces_bound h sz sx (by positivity)
  intro S _
  apply pieces_bound h sz sx (exp_pos _).le
  intro R hr
  apply (probe_le _ _ _ _).trans
  apply (pow_to_exp (by norm_num : 0 ≤ (1/2:ℝ))
    (show (1/2:ℝ) ≤ exp (-1/2) by linarith [add_one_le_exp (-1/2)]) _).trans
  rw [exp_le_exp]
  have a := fresh_size R
  rw [Fintype.card_fin] at a
  unfold Flip.m at hr
  have u : (n:ℝ) ≤ 2*(fresh R).card := by exact_mod_cast (show n ≤ 2*(fresh R).card by omega)
  linarith

def width (n : ℕ) := 16*(Flip.K n+Flip.C+1)

lemma width_log (h : cutoff ≤ n) : (width n:ℝ) ≤ 5000000000 * log n := by
  have u := Nat.ceil_lt_add_one (show 0 ≤ 128*log (n:ℝ) by linarith [Flip.log4 h])
  unfold width Flip.K Flip.C
  push_cast
  linarith [Flip.log4 h]

lemma width_le (h : cutoff ≤ n) : width n ≤ n := by
  rw [←Nat.cast_le (α:=ℝ)]
  linarith [width_log h,log_at_scale h,Flip.log4 h]

theorem append_columns {A : Matrix (Fin n) (Fin n) ℤ} {P : Finset (Fin n)}
    (h : cutoff ≤ n) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A (Flip.K n + Flip.C)) (short : FewShort A P (Flip.m n) L) :
    ∃ C : Matrix (Fin n) (Fin (width n)) ℤ, Binary C ∧
      PrimRows (start A C) (topSet (Fin n) (Fin (width n))) ∧
      FewShort (start A C) (topSet (Fin n) (Fin (width n))) (Flip.m n) L := by
  have p := prim_miss (Y:=Fin (width n)) b nz df (by rw [Fintype.card_fin]; unfold width; omega)
  have q := flagged_bound h (width_le h) b
  have r : (Fintype.card (Fin n):ℝ)^2 * exp (-(Fintype.card (Fin (width n)):ℝ)/16) ≤
      exp (-log n) := by
    rw [Fintype.card_fin,Fintype.card_fin,←exp_log (Flip.real_pos h),←exp_nat_mul,←exp_add,exp_le_exp]
    rw [exp_log (Flip.real_pos h)]
    have u : 128*log n ≤ (Flip.K n:ℝ) := Nat.le_ceil _
    unfold width
    push_cast
    linarith [Flip.log4 h,Nat.cast_nonneg (α:=ℝ) Flip.C]
  have s : exp (-log n) + exp (-log n) < 1 := by
    rw [exp_neg,exp_log (Flip.real_pos h)]
    have u : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := Flip.size h; omega)
    have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) u
    rw [one_div] at v
    linarith
  obtain ⟨w,ok⟩ := pr_exists (((pr_or _ _).trans (add_le_add (p.trans r) q)).trans_lt s)
  have t := not_or.mp ok
  exact ⟨columns w,columns_bit _,not_not.mp t.1,transfer_short short t.2⟩

end
end BD.Fair
