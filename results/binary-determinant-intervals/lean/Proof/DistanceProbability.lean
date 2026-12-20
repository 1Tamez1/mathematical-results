import Proof.DistanceTest
import Proof.PivotLarge

/-! Sum over small primes and initial steps without a logarithmic
factor multiplying the main Fourier term. -/
namespace BD.Distance
open BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n k T L : ℕ} {H : Pad X k}

-- Name the intermediate product to stay within typeclass search depth.
local instance picksFintype {Ω : Type} [Fintype Ω] [DecidableEq Ω] :
    Fintype (Picks Ω) := inferInstance

lemma small_at (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) {i : Fin k}
    (hi : i.val < early k L) :
    pr (fun w => ∃ p : Nat.Primes, p.val ≤ T ∧ stalls H p i w) ≤
      6*((1/2:ℝ)^(early k L-i.val) / 1024 + 2/(T:ℝ)^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prime_budget r (by positivity)) (by norm_num))
  rw [mul_sum]
  apply le_trans (pr_union (below T) (fun p => stalls H p i) ?_)
  · apply sum_le_sum
    intro p hp
    rw [pr_resample i]
    exact expect_le univ_nonempty fun w _ => small_stall r short hi p (mem_below.mp hp) w
  rintro w ⟨p,hp,e⟩
  exact ⟨p,mem_below.mpr hp,e⟩

def small_losses (H : Pad X k) (L T : ℕ) (w : SeedsD X k) :=
  ∃ i : Fin k, i.val < early k L ∧ ∃ p : Nat.Primes, p.val ≤ T ∧ stalls H p i w

theorem small_sum (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) :
    pr (small_losses H L T) ≤ 1/4 := by
  let s := univ.filter (fun i : Fin k => i.val < early k L)
  have lt (i) (hi : i ∈ s) : i.val < early k L := (mem_filter.mp hi).2
  apply le_trans (pr_union s (fun i w => ∃ p : Nat.Primes, p.val ≤ T ∧ stalls H p i w)
    (by rintro w ⟨i,hi,e⟩; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,e⟩))
  apply (sum_le_sum (s:=s) (fun i hi => small_at r short (lt i hi))).trans
  rw [←mul_sum,sum_add_distrib,←sum_div,sum_const,nsmul_eq_mul]
  have kp : (s.card:ℝ) ≤ k := by exact_mod_cast (by simpa using card_le_univ s : s.card ≤ k)
  have pt := r.pos
  have hi : s.card * (2/(T:ℝ)^2) ≤ 1/100 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [kp,r.columns,show (1:ℝ) ≤ T by linarith [r.big],
      mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ T by linarith [r.big]) pt.le,
      Nat.cast_nonneg (α:=ℝ) k]
  linarith only [hi,power_budget _ lt]

def after (H : Pad X k) (T : ℕ) (i : Fin k) (e : Labels X k) (j : Fin k) (w : SeedsD X k) :=
  T < (announce H i e w).val ∧ stalls H (announce H i e w) j w

def repeated (H : Pad X k) (L T : ℕ) (i : Fin k) (e : Labels X k)
    (s : Finset (Fin k)) (w : SeedsD X k) :=
  (∀ j ∈ s, i < j ∧ j.val < early k L) ∧ ∀ j ∈ s, after H T i e j w

lemma repeated_bound (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L)
    (i : Fin k) (e : Labels X k) (s : Finset (Fin k)) :
    pr (repeated H L T i e s) ≤ (24/(T:ℝ))^s.card := by
  by_cases a : ∀ j ∈ s, i < j ∧ j.val < early k L
  · apply (pr_mono (Q:=fun w => ∀ j ∈ s, after H T i e j w) (fun _ hw => hw.2)).trans
    apply pr_many _ _ (by positivity)
    · intro j hj l _ lt w x hx
      unfold after at *
      rwa [announce_past _ ((a j hj).1.trans lt),stalls_past _ _ _ lt] at hx
    intro j hj w
    have le := (a j hj).1
    simp only [after,announce_past H le e w]
    by_cases v : T < (announce H i e w).val
    · exact (pr_mono (fun _ hw => hw.2)).trans (large_stall r short (a j hj).2 _ v w)
    rw [pr_false (fun _ hw => v hw.1)]
    positivity
  rw [pr_false (fun _ hw => a hw.1)]
  positivity

def excess (H : Pad X k) (L T : ℕ) (w : SeedsD X k) :=
  ∃ (i : Fin k) (e : Labels X k) (s : Finset (Fin k)), s.card = 20 ∧ repeated H L T i e s w

lemma large_count (r : RangeOK n k T)
    (short : FewShort H (topSet X (Fin k)) (Flip.m n) L) :
    pr (excess H L T) ≤
      (k:ℝ) * (Fintype.card (Labels X k) * ((k.choose 20:ℝ) * (24/(T:ℝ))^20)) := by
  apply le_trans (pr_all_index (a:=Fintype.card (Labels X k) *
    ((k.choose 20:ℝ) * (24/(T:ℝ))^20)) ?_) (by rw [Fintype.card_fin])
  intro i
  apply pr_all_index
  intro e
  apply pr_powerset
  intro s hs
  simpa only [hs] using repeated_bound r short i e s

lemma product_bound (r : RangeOK n k T) :
    (k:ℝ) * (2048*(T:ℝ)^8 * ((k:ℝ)^20 * (24/(T:ℝ))^20)) ≤ 1/4 := by
  have pt := r.pos
  have gt : 1000000*(k:ℝ)^2 ≤ T := by exact_mod_cast r.grow
  have kt : (k:ℝ) ≤ T := by linarith [r.columns,Nat.cast_nonneg (α:=ℝ) k]
  have hi := pow_le_pow_left₀ (by positivity) gt 10
  have a : (4:ℝ)*2048*24^20 ≤ 1000000^10 := by norm_num
  have z : (1:ℝ) ≤ T := by linarith [r.big]
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = (4*2048*24^20)*((k:ℝ)^2)^10 * k * (T:ℝ)^8 := by ring
    _ ≤ 1000000^10*((k:ℝ)^2)^10 * T * (T:ℝ)^8 := by gcongr
    _ ≤ (T:ℝ)^10 * T * (T:ℝ)^8 := by rw [←mul_pow]; gcongr
    _ = (T:ℝ)^19 := by ring
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ z (by decide)

theorem large_sum (r : RangeOK n k T) {H : Pad (Fin n) k}
    (short : FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) L) :
    pr (excess H L T) ≤ 1/4 := by
  apply (large_count r short).trans
  apply le_trans _ (product_bound r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul (label_budget r) _ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow k 20) (by positivity)

theorem conditioned_bound (r : RangeOK n k T) {H : Pad (Fin n) k}
    (b : Binary H) (u : ready H) (nz : H.det ≠ 0)
    (prim : PrimRows H (topSet (Fin n) (Fin k)))
    (short : FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) L) :
    pr (fun w => ¬deficiency (run H w k) (L+40)) ≤ 1/2 := by
  have d := (pr_or _ _).trans (add_le_add (small_sum r short) (large_sum r short))
  apply le_trans _ (d.trans (by norm_num))
  apply pr_mono
  intro w bad
  unfold deficiency at bad
  push_neg at bad
  obtain ⟨p,hp⟩ := bad
  obtain ⟨i,e,s,hi,mi,eq,sz,t⟩ := record_stalls b u nz prim hp
  rcases le_or_gt p.val T with h|h
  · exact Or.inl ⟨i,hi,p,h,mi⟩
  apply Or.inr
  refine ⟨i,e,s,sz,fun j hj => ⟨(t j hj).1,(t j hj).2.1⟩,?_⟩
  intro j hj
  unfold after
  rw [eq]
  exact ⟨h,(t j hj).2.2⟩

theorem conditioned_rows (r : RangeOK n k T) {H : Pad (Fin n) k}
    (b : Binary H) (u : ready H) (nz : H.det ≠ 0)
    (prim : PrimRows H (topSet (Fin n) (Fin k)))
    (short : FewShort H (topSet (Fin n) (Fin k)) (Flip.m n) L) :
    ∃ G : Pad (Fin n) k, Binary G ∧ G.det ≠ 0 ∧
      (∀ j : Fin n, G (Sum.inl j) = H (Sum.inl j)) ∧
      |H.det| ≤ 4^k * |G.det| ∧ deficiency G (L+40) := by
  obtain ⟨w,ok⟩ := pr_exists ((conditioned_bound r b u nz prim short).trans_lt (by norm_num))
  have z : (run H w k).det ≠ 0 := by
    intro e
    have d := real_volume u nz w
    rw [e,abs_zero,mul_zero] at d
    exact (abs_pos.mpr nz).not_ge d
  exact ⟨run H w k,run_binary b w le_rfl,z,
    run_top H w le_rfl,real_volume u nz w,not_not.mp ok⟩

end
end BD.Distance
