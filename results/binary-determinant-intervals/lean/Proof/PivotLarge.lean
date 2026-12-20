import Proof.PivotSmall

/-! Twenty later failures are charged to a single prime recorded after
the first one. No test of a future row is conditioned on a future list. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n k T L : ℕ} {H : Pad X k}

def later (H : Pad X k) (T : ℕ) (i : Fin k) (e : Labels X k) (j : Fin k) (w : Seeds X k) :=
  T < (recorded H i e w).val ∧ miss H (recorded H i e w) j w

def suspect (H : Pad X k) (L T : ℕ) (i : Fin k) (e : Labels X k)
    (s : Finset (Fin k)) (w : Seeds X k) :=
  (∀ j ∈ s, i < j ∧ j.val < early k L) ∧ ∀ j ∈ s, later H T i e j w

lemma suspect_bound (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L)
    (i : Fin k) (e : Labels X k) (s : Finset (Fin k)) :
    pr (suspect H L T i e s) ≤ (4/(T:ℝ))^s.card := by
  by_cases a : ∀ j ∈ s, i < j ∧ j.val < early k L
  · apply (pr_mono (Q:=fun w => ∀ j ∈ s, later H T i e j w) (fun _ hw => hw.2)).trans
    apply pr_many _ _ (by positivity)
    · intro j hj l _ lt w x hx
      unfold later at *
      rwa [recorded_past _ ((a j hj).1.trans lt),miss_past _ _ _ lt] at hx
    intro j hj w
    have le := (a j hj).1
    simp only [later,recorded_past H le e w]
    by_cases v : T < (recorded H i e w).val
    · exact (pr_mono (fun _ hw => hw.2)).trans (r.large_test short (a j hj).2 _ v w)
    rw [pr_false (fun _ hw => v hw.1)]
    positivity
  rw [pr_false (fun _ hw => a hw.1)]
  positivity

def big_bad (H : Pad X k) (L T : ℕ) (w : Seeds X k) :=
  ∃ (i : Fin k) (e : Labels X k) (s : Finset (Fin k)), s.card = 20 ∧ suspect H L T i e s w

lemma big_count (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) :
    pr (big_bad H L T) ≤
      (k:ℝ) * (Fintype.card (Labels X k) * ((k.choose 20:ℝ) * (4/(T:ℝ))^20)) := by
  apply le_trans (pr_all_index (a:=Fintype.card (Labels X k) *
    ((k.choose 20:ℝ) * (4/(T:ℝ))^20)) ?_) (by rw [Fintype.card_fin])
  intro i
  apply pr_all_index
  intro e
  apply pr_powerset
  intro s hs
  simpa only [hs] using suspect_bound r short i e s

lemma label_budget (r : RangeOK n k T) :
    (Fintype.card (Labels (Fin n) k):ℝ) ≤ 2048*(T:ℝ)^8 := by
  simp only [Labels,slots,Both,Fintype.card_fin,Fintype.card_sum,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one]
  have nk : (k:ℝ) ≤ n := by exact_mod_cast r.small
  have b : (n:ℝ) ≤ (2*(T:ℝ))^4 := by exact_mod_cast r.high
  have c : (n:ℝ)+k ≤ 32*(T:ℝ)^4 := by linarith
  have v := mul_self_le_mul_self (by positivity) c
  have t := one_le_pow₀ (n:=8) (show (1:ℝ) ≤ T by linarith [r.big])
  linarith only [v,t]

lemma power_bound (r : RangeOK n k T) :
    (k:ℝ) * (2048*(T:ℝ)^8 * ((k:ℝ)^20 * (4/(T:ℝ))^20)) ≤ 1/4 := by
  have pt := r.pos
  have gt : 1000000*(k:ℝ)^2 ≤ T := by exact_mod_cast r.grow
  have kt : (k:ℝ) ≤ T := by linarith [r.columns,Nat.cast_nonneg (α:=ℝ) k]
  have hi := pow_le_pow_left₀ (by positivity) gt 10
  have a : (4:ℝ)*2048*4^20 ≤ 1000000^10 := by norm_num
  have z : (1:ℝ) ≤ T := by linarith [r.big]
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = (4*2048*4^20)*((k:ℝ)^2)^10 * k * (T:ℝ)^8 := by ring
    _ ≤ 1000000^10*((k:ℝ)^2)^10 * T * (T:ℝ)^8 := by gcongr
    _ ≤ (T:ℝ)^10 * T * (T:ℝ)^8 := by rw [←mul_pow]; gcongr
    _ = (T:ℝ)^19 := by ring
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ z (by decide)

theorem big_bound (r : RangeOK n k T) {H : Pad (Fin n) k}
    (short : FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) L) :
    pr (big_bad H L T) ≤ 1/4 := by
  apply (big_count r short).trans
  apply le_trans _ (power_bound r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul (label_budget r) _ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow k 20) (by positivity)

theorem pivot_bound (r : RangeOK n k T) {H : Pad (Fin n) k}
    (b : Binary H) (u : ready H) (nz : H.det ≠ 0)
    (prim : PrimRows H (topSet (Fin n) (Fin k)))
    (short : FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) L) :
    pr (fun w => ¬deficiency (history H w k) (L+40)) ≤ 1/2 := by
  have d := (pr_or _ _).trans (add_le_add (small_bound r short) (big_bound r short))
  apply le_trans _ (d.trans (by norm_num))
  apply pr_mono
  intro w bad
  unfold deficiency at bad
  push_neg at bad
  obtain ⟨p,hp⟩ := bad
  obtain ⟨i,e,s,hi,mi,eq,sz,t⟩ := capture b u nz prim hp
  rcases le_or_gt p.val T with h|h
  · exact Or.inl ⟨i,hi,p,h,mi⟩
  apply Or.inr
  refine ⟨i,e,s,sz,fun j hj => ⟨(t j hj).1,(t j hj).2.1⟩,?_⟩
  intro j hj
  unfold later
  rw [eq]
  exact ⟨h,(t j hj).2.2⟩

theorem append_rows (r : RangeOK n k T) {H : Pad (Fin n) k}
    (b : Binary H) (u : ready H) (nz : H.det ≠ 0)
    (prim : PrimRows H (topSet (Fin n) (Fin k)))
    (short : FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) L) :
    ∃ G : Pad (Fin n) k, Binary G ∧ G.det ≠ 0 ∧
      (∀ j : Fin n, G (Sum.inl j) = H (Sum.inl j)) ∧
      |H.det| ≤ 2^k * |G.det| ∧ deficiency G (L+40) := by
  obtain ⟨w,ok⟩ := pr_exists ((pivot_bound r b u nz prim short).trans_lt (by norm_num))
  exact ⟨history H w k,history_binary b w le_rfl,history_ne u nz w le_rfl,
    history_top H w le_rfl, history_det u w le_rfl,not_not.mp ok⟩

end
end BD.Fair
