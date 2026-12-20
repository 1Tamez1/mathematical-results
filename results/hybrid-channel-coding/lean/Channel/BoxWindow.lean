import Channel.LemmaFive
import Channel.Lower

/-! A second derivation of the exceptional lower bound, now through
the genuine box parity estimate, using the Section 5 discretization.
The same small-quota tuning lemmas suffice. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r m k d M : ℕ} {L ε δ p : ℝ}

lemma window_via (A : Encoder n r m k d M)
    (bound : ∀ {R : ℕ → ℕ} {u : ℕ}, Scales R u → 0 < u →
      1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k (standard n r d M) R +
        errorCost m k (sparseCost n r k A.bad.card) R))
    (h : k ≤ r)
    (b : fraction n r A.bad.card ≤ 1/2) (c : loadRatio n r k d M < quota r k) :
    Witness n r m k d M A.bad.card := by
  rcases le_or_gt (quota r k) (fraction n r A.bad.card) with z|z
  · exact A.large h b z c
  obtain ⟨R,v,t⟩ := (A.slack c).tune k
  have e := bound v (v.pos _)
  unfold uniformCost errorCost at e
  obtain ⟨j,u,y⟩ := exceed e (absorbed h t)
  obtain ⟨q,w⟩ := required h (v.pos j) u y
  have a : 0 < j := by
    by_contra! p
    rw [show j = 0 by omega,pow_zero,pow_zero,mul_one,mul_one] at w
    exact z.not_ge w.le
  exact ⟨j,a,u,R j,by exact_mod_cast v.pos j,
    by exact_mod_cast q.resolve_left a.ne',(t.reverse j a u).le,w.le⟩

lemma box_window (A : Encoder n r m k d M) (h : k ≤ r)
    (b : fraction n r A.bad.card ≤ 1/2) (c : loadRatio n r k d M < quota r k) :
    Witness n r m k d M A.bad.card :=
  window_via A (fun v p => encoder_boxes A v p) h b c

lemma from_encoder {t : ℕ} (A : Encoder n (k+m) t k (radius ε n) M)
    (wit : fraction n (k+m) A.bad.card ≤ 1/2 →
      loadRatio n (k+m) k (radius ε n) M < quota (k+m) k →
      Witness n (k+m) t k (radius ε n) M A.bad.card)
    (a : 1 ≤ ε * (n+1:ℕ)) (y : ((n+1:ℕ):ℝ) ≤ L*extent k δ) (x : (t:ℝ) ≤ extent k δ)
    (u : 0 < ε) (q : fraction n (k+m) A.bad.card ≤ p) (b : p ≤ 1/2) :
    Opportunity k m M L ε δ p := by
  have j := width_pos n (radius ε n)
  have c := width_control a u
  have d : loadRatio n (k+m) k (radius ε n) M ≤ (M:ℝ)*(5*ε)^m := by
    rw [loadRatio,add_tsub_cancel_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le c _) (by positivity)
  rcases le_or_gt (quota (k+m) k) (loadRatio n (k+m) k (radius ε n) M) with w|w
  · exact Or.inl (w.trans d)
  obtain ⟨i,r,s,o⟩ := wit (q.trans b) w
  exact Or.inr ⟨i,r,s,o.inflate (mul_nonneg (by positivity) (pow_nonneg j.le _))
    j.le (by unfold fraction; positivity) (by positivity) c d q x y⟩

def steps (L δ : ℝ) := ⌈4*L/δ⌉₊ - 1

lemma original_steps (l : 1 ≤ L) (d : 0 < δ) :
    steps L δ + 1 = ⌈4*L/δ⌉₊ := by
  have t := zero_lt_one.trans_le l
  exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))

lemma step_bounds (l : 1 ≤ L) (d : 0 < δ) (b : δ ≤ 1) (e : δ ≤ ε) (u : 0 < k) :
    1 ≤ ε * (steps L δ+1:ℕ) ∧ ((steps L δ+1:ℕ):ℝ) ≤ L*extent k δ ∧
    (⌊2/δ⌋₊:ℝ) ≤ extent k δ := by
  rw [original_steps l d]
  have z := zero_lt_one.trans_le l
  have f : (1:ℝ) ≤ k := by exact_mod_cast u
  have y := Nat.le_ceil (4*L/δ)
  have a := (div_le_iff₀' d).mp y
  have w := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) ⌈4*L/δ⌉₊)
  refine ⟨by linarith,?_,?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*L/δ)).le.trans ?_
    rw [extent,← mul_div_assoc,div_add_one d.ne',div_le_div_iff_of_pos_right d]
    nlinarith
  exact (Nat.floor_le (by positivity : 0 ≤ 2/δ)).trans
    (div_le_div_of_nonneg_right (by linarith) d.le)

theorem box_opportunity {C : RealCode (k+m) k M L} (h : RangeOK L ε δ) (b : p ≤ 1/2)
    (u : 0 < k) (e : δ ≤ ε) (t : Pass C (uniform (k+m)) ε δ p) :
    Opportunity k m (colors M k) L ε δ p := by
  let n := steps L δ
  obtain ⟨a,y,x⟩ := step_bounds h.slope h.positive h.noise e u
  obtain ⟨z,v,g⟩ := section_grid n t
  have f : 4*L/δ ≤ (n+1:ℕ) := by
    unfold n
    rw [original_steps h.slope h.positive]
    exact Nat.le_ceil _
  obtain ⟨A,_,q⟩ := colored_encoder _ g h.positive f h.slope
  exact from_encoder A (box_window A (Nat.le_add_right k m)) a y x h.tolerance q b

theorem box_exceptional {C : RealCode (k+m) k M L} (h : RangeOK L ε δ) (b : p ≤ 1/2)
    (u : 0 < k) (e : δ ≤ ε) (v : ε ≤ 1) (t : Pass C (uniform (k+m)) ε δ p) :
    best k m (1/ε) L δ p ≤ credit k m * (k+k+1:ℝ)^k * M := by
  have l := zero_lt_one.trans_le h.slope
  have a := h.tolerance
  have g := (box_opportunity h b u e t).fund a v (levels_bounds a v).2.2 h.positive l
  have z := funded_lower g l h.positive (by positivity : 0 < 1/ε) (level_control a v).2.1
  simp only [colors_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at z
  exact z.trans_eq (by ring)

end
end Channel.Overlap
