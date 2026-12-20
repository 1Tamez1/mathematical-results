import Channel.ModBudget

/-! Theorem 7 for positive noise with one constant for all admissible
moduli, including horizontal portions of the graph. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {m M : ℕ} {ω : ℝ → ℝ} {a L t ε δ p σ R : ℝ}

lemma save_bound (m : ℕ) (u : 0 < ε) (d : 0 < δ)
    (hi : ε ≤ 2*R*δ ∨ max δ (ω (p*ε)) ≤ 2*R*δ) :
    (1/ε)^m ≤ 2 * rate m ω ε δ p * R := by
  have v := zero_le_one.trans (rate_ge m ω ε δ p)
  apply le_of_mul_le_mul_right _ d
  rw [show 2*rate m ω ε δ p*R*δ = rate m ω ε δ p*(2*R*δ) by ring]
  rcases hi with h|h
  · have g : (1/ε)^(1+m)*δ ≤ rate m ω ε δ p := (le_max_right _ _).trans (le_max_left _ _)
    refine le_trans ?_ (mul_le_mul g h u.le v)
    rw [pow_add,pow_one]
    exact le_of_eq (by field_simp)
  have f : (1/ε)^m * stage ω ε δ p ≤ rate m ω ε δ p := le_max_right _ _
  have j := d.trans_le (le_max_left δ (ω (p*ε)))
  refine le_trans ?_ (mul_le_mul f h j.le v)
  rw [stage,mul_assoc,div_mul_cancel₀ _ j.ne']

def buildConst (m : ℕ) := max (2*loss 1 m) (overhead 1 m 1 (cost m) * (3^m*2 + 1))

lemma cheap (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (dd : δ ≤ 1) (b : 0 ≤ p) (pe : p ≤ 1) (e : min ε (ω (p*ε)) ≤ 2*δ) :
    ∃ M, Short (1+m) ω ε δ p M ∧ (M:ℝ) ≤ buildConst m * rate m ω ε δ p := by
  obtain ⟨M,c,w⟩ := (positive_all 1 m ⟨le_rfl,u,d,dd⟩ v).2
  rw [allPrice_reduced 1 m (by positivity) d.le dd le_rfl] at w
  have g : (1/ε)^m ≤ 2*rate m ω ε δ p := by
    rw [← mul_one (2*rate m ω ε δ p)]
    refine save_bound m u d ?_
    rw [mul_one]
    exact (min_le_iff.mp e).imp_right (fun h => max_le (by linarith) h)
  have f : floorPrice (1+m) 1 (1/ε) δ ≤ rate m ω ε δ p := by
    rw [floorPrice,volumePrice,pow_one]
    exact le_max_left _ _
  have z := zero_le_one.trans (rate_ge m ω ε δ p)
  have l := zero_le_one.trans (loss_one 1 m)
  refine ⟨M,flat_short s c b pe,w.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (max_le (by linarith : floorPrice (1+m) 1 (1/ε) δ ≤
      2*rate m ω ε δ p) g) l).trans ?_
  rw [← mul_assoc,mul_comm (loss 1 m)]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) z

lemma buy (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (b : 0 ≤ p) (e : p ≤ 1) (big : 2*δ ≤ min ε (ω (p*ε))) :
    ∃ M, Short (1+m) ω ε δ p M ∧ (M:ℝ) ≤ buildConst m * rate m ω ε δ p := by
  let R := min ε (ω (p*ε)) / (2*δ)
  have one : 1 ≤ R := (one_le_div (by positivity : 0 < 2*δ)).mpr big
  have pr := zero_lt_one.trans_le one
  have eq : 2*R*δ = min ε (ω (p*ε)) := by
    rw [mul_comm 2,mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  have h := le_min_iff.mp eq.le
  have w : 0 < p := b.lt_of_ne (by
    intro z
    subst p
    rw [zero_mul,s.zero] at h
    exact (by positivity : 0 < 2*R*δ).not_ge h.2)
  obtain ⟨n,y,q⟩ := levels_bounds u v
  obtain ⟨M,c,pay⟩ := obtainable s u v d w e n y q m one h.1 h.2
  have g := save_bound (ω:=ω) (p:=p) m u d (R:=R) (by
    rw [eq]
    rcases le_total ε (ω (p*ε)) with z|z
    · exact Or.inl (le_min le_rfl z)
    exact Or.inr (max_le (by linarith) (le_min z le_rfl)))
  have f := pow_le_pow_left₀ (by positivity) (level_control u v).2.2.2 m
  rw [mul_pow] at f
  have pos : 0 ≤ overhead 1 m 1 (cost m) := by
    unfold overhead cost rounding reserve extras expense
    positivity
  have t := rate_ge m ω ε δ p
  refine ⟨M,c,le_of_mul_le_mul_right (pay.trans ?_) pr⟩
  have w₁ := f.trans (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (3:ℝ)^m))
  have w₂ := le_mul_of_one_le_left pr.le t
  refine (mul_le_mul_of_nonneg_left (add_le_add w₁ w₂) pos).trans ?_
  rw [show 3^m*(2*rate m ω ε δ p*R)+rate m ω ε δ p*R =
    (3^m*2+1)*(rate m ω ε δ p*R) by ring,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (zero_le_one.trans t)) pr.le

def factor (m : ℕ) := max (converseConst m) (buildConst m)

theorem short_positive (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (dd : δ ≤ 1) (b : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Short (1+m) ω ε δ p) (rate m ω ε δ p) (factor m) ∧
    Order (Uniform (1+m) ω ε δ p) (rate m ω ε δ p) (factor m) := by
  have lo (M) (c : Uniform (1+m) ω ε δ p M) : rate m ω ε δ p ≤ factor m * M :=
    (lower s u v d dd b e c).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨M,c,q⟩ : ∃ M, Short (1+m) ω ε δ p M ∧ (M:ℝ) ≤ buildConst m * rate m ω ε δ p := by
    rcases le_total (min ε (ω (p*ε))) (2*δ) with g|g
    · exact cheap s m u v d dd b (by linarith) g
    exact buy s m u v d b (by linarith) g
  have up : (M:ℝ) ≤ factor m * rate m ω ε δ p :=
    q.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (rate_ge m ω ε δ p)))
  exact ⟨⟨fun i a => lo i (Short.worst a _ (uniform_prior _)),M,c,up⟩,
    lo,M,c.worst _ (uniform_prior _),up⟩

theorem positive (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (dd : δ ≤ 1) (b : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Worst (1+m) ω ε δ p) (rate m ω ε δ p) (factor m) ∧
    Order (Uniform (1+m) ω ε δ p) (rate m ω ε δ p) (factor m) := by
  obtain ⟨⟨_,M,c,q⟩,z⟩ := short_positive s m u v d dd b e
  exact ⟨⟨fun i a => z.1 i (a _ (uniform_prior _)),M,c.worst,q⟩,z⟩

end
end Channel.Modulus

