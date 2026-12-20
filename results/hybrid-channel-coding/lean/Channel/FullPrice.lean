import Channel.FullLimit

/-! A necessary condition for attaining the separated packing bound.
The speed test is quantifier-free and exact on the projection budget. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

lemma qpos (t : 0 < ε) : 0 < perAxis ε :=
  Nat.ceil_pos.mpr (by positivity)

lemma qlarge (t : 0 < ε) (v : ε < 1/2) : 1 < perAxis ε := by
  apply Nat.lt_ceil.mpr
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  linarith

theorem full_capacity (a : Pass C (uniform r) ε δ 0) (t : 0 < ε) (d : 0 < δ)
    (l : 1 ≤ L) (o : 0 < k) (v : δ < 1/2)
    (e : perAxis ε ^ r = M * perAxis δ ^ k) :
    (perAxis δ:ℝ)*(2*δ) ≤ 1 + L*((perAxis ε:ℝ)*(2*ε)-1) := by
  obtain ⟨n,f,u,w⟩ := Digital.tune t
  obtain ⟨m,g,b,_⟩ := Digital.tune d
  change n+1 = perAxis ε at f
  change m+1 = perAxis δ at g
  have z := qlarge d v
  rw [← f,← g] at e
  rw [← g,← f,Nat.cast_succ,Nat.cast_succ]
  rw [Nat.cast_succ] at w
  exact limit a t d l o (by omega) b u w e

lemma bin_compare (a : Pass C (uniform r) ε δ 0) (t : 0 < ε) (d : 0 < δ)
    (o : 0 < k) (j : k ≤ r) (g : M ≤ perAxis ε ^ (r-k)) :
    perAxis ε ≤ perAxis δ := by
  have h := (volume_zero t d a).trans (Nat.mul_le_mul_right _ g)
  have f : perAxis ε ^ (r-k) * perAxis ε ^ k = perAxis ε ^ r := by
    rw [← pow_add,Nat.sub_add_cancel j]
  rw [← f] at h
  exact (Nat.pow_le_pow_iff_left o.ne').mp
    (Nat.le_of_mul_le_mul_left h (pow_pos (qpos t) _))

lemma lower (a : Pass C (uniform r) ε δ 0) (t : 0 < ε) (d : 0 < δ)
    (j : k ≤ r) (e : 1 ≤ (perAxis ε:ℝ)*(2*δ)) : perAxis ε ^ (r-k) ≤ M := by
  have q : perAxis δ ≤ perAxis ε := Nat.ceil_le.mpr
    ((div_le_iff₀ (by positivity)).mpr e)
  have h := (volume_zero t d a).trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left q k))
  have f : perAxis ε ^ (r-k) * perAxis ε ^ k = perAxis ε ^ r := by
    rw [← pow_add,Nat.sub_add_cancel j]
  rw [← f] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos (qpos t) _)

lemma cheap (t : 0 < ε) (l : 1 ≤ L) (d : 0 ≤ δ)
    (s : (perAxis ε:ℝ)*(2*δ) ≤ 1) : Allows L ε δ := by
  have f : 1 ≤ (perAxis ε:ℝ)*(2*ε) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have b := mul_nonneg (zero_le_one.trans l) (sub_nonneg.mpr f)
  refine ⟨?_,by linarith⟩
  rcases d.eq_or_lt with h|h
  · simp [← h]
  linarith

theorem necessary (a : Pass C (uniform r) ε δ 0) (t : 0 < ε) (v : ε < 1/2)
    (d : 0 < δ) (l : 1 ≤ L) (o : 0 < k) (j : k ≤ r)
    (g : M ≤ perAxis ε ^ (r-k)) : Allows L ε δ := by
  rcases le_or_gt ((perAxis ε:ℝ)*(2*δ)) 1 with s|s
  · exact cheap t l d.le s
  have e := le_antisymm (bin_compare a t d o j g)
    (Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr s.le))
  have u := qlarge t v
  rw [e] at u
  have q : δ < 1/2 := by
    have z := (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp u)
    push_cast at z
    linarith
  have z : perAxis ε ^ r = M * perAxis δ ^ k := by
    rw [le_antisymm g (lower a t d j s.le),← e,← pow_add,Nat.sub_add_cancel j]
  have w := full_capacity a t d l o q z
  rw [← e] at w
  obtain ⟨n,f,b,_⟩ := Digital.tune d
  change n+1 = perAxis δ at f
  refine ⟨?_,w⟩
  rw [e,← f,Nat.cast_succ,add_sub_cancel_right]
  exact b

end
end Channel.Saturation
