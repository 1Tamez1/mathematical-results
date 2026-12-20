import Channel.GaugeTransfer

/-! The two-sided theorem for arbitrary monotone gauges, using adjusted
noise and the concave envelope. All comparison constants precede the
choice of gauge. -/
namespace Channel.Modulus.Gauge
open MeasureTheory
open scoped Classical
noncomputable section

variable {ω ψ : ℝ → ℝ} {a b ε δ p T S D : ℝ} {r M m : ℕ}

lemma transport {P Q R : ℕ → Prop} (d : 1 ≤ D)
    (lo : ∀ M, P M → Q M) (hi : ∀ M, R M → P M)
    (l : Order Q S D) (u : Order R T D) (e : T ≤ 8*S) (v : 0 ≤ T) :
    Order P T (8*D) := by
  obtain ⟨_,i,h,t⟩ := u
  refine ⟨fun j g => e.trans ((mul_le_mul_of_nonneg_left (l.1 _ (lo j g))
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (mul_assoc _ _ _).symm),i,hi _ h,t.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans d) (by norm_num)) v

lemma full_shrink (m : ℕ) (u : 0 < ε) (a : ℝ) :
    full m ε a ≤ 8 * full m ε (a/8) := by
  unfold full
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  exact max_le_max (le_mul_of_one_le_left (by positivity) (by norm_num)) (by linarith)

theorem orders (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ω, Gauge ω → ∀ ε δ p, Admissible 1 ε δ p →
      let a := effective ω δ
      let g := normalized ω
      Order (All (1+m) ω ε δ) (full m ε a) K ∧
      Order (Worst (1+m) ω ε δ p) (total m g ε a p) K ∧
      Order (Uniform (1+m) ω ε δ p) (total m g ε a p) K := by
  obtain ⟨D,d,t⟩ := total_orders m
  refine ⟨8*D,by linarith,?_⟩
  intro ω w ε δ p h
  let a := effective ω δ
  obtain ⟨b,e⟩ := w.effective_mem h.noise
  have q : Admissible 1 ε a p := ⟨le_rfl,h.acc,h.coarse,b,e,h.risk,h.half⟩
  have y : Admissible 1 ε (a/8) p := ⟨le_rfl,h.acc,h.coarse,
    div_nonneg b (by norm_num),by change a ≤ 1 at e; linarith,h.risk,h.half⟩
  obtain ⟨A,B,C⟩ := t _ w.shape _ _ _ q
  obtain ⟨U,V,W⟩ := t _ w.shape _ _ _ y
  have i := w.lower h.noise
  have o := w.upper δ
  have u := h.acc
  have z : 0 ≤ full m ε a := (by positivity : 0 ≤ (1/ε)^m).trans (le_max_left _ _)
  have f := total_shrink m (ω:=normalized ω) (p:=p) u h.coarse b (by norm_num : (1:ℝ) ≤ 8)
  have j := zero_le_one.trans (total_one m (normalized ω) u h.coarse a p)
  exact ⟨transport d (fun _ => i.all) (fun _ => o.all) U A (full_shrink m u _) z,
    transport d (fun _ => i.worst) (fun _ => o.worst) V B f j,
    transport d (fun _ => i.fixed) (fun _ => o.fixed) W C f j⟩

lemma zero_noise (h : 0 < scale ω) : effective ω 0 = 0 := by
  simp only [effective,if_neg h.ne',mul_zero,zero_div,min_eq_right zero_le_one]

theorem one (w : Gauge ω) (h : 0 < scale ω) (r : ℕ)
    (u : 0 < ε) (v : ε ≤ 1) (b : 0 ≤ p) (e : 0 < p ∨ Steep ω) :
    Worst r ω ε 0 p 1 ∧ size r ω ε 0 p = 1 := by
  have j : Worst r (normalized ω) ε 0 p 1 := by
    rcases e with q|q
    · exact (positive_exception w.shape r u v q).1
    exact (infinite_zero w.shape ((w.steep_iff h).mpr q) r u v b).1
  have f := w.upper 0
  rw [zero_noise h] at f
  exact ⟨f.worst j,single_message (f.worst j) (fun _ x => x.one)⟩

theorem finite (w : Gauge ω) (h : 0 < scale ω) (g : ¬ Steep ω) (m : ℕ)
    (u : 0 < ε) (v : ε ≤ 1) :
    Order (Worst (1+m) ω ε 0 0) ((1/ε)^m) (scalarFactor m) ∧
    Order (Uniform (1+m) ω ε 0 0) ((1/ε)^m) (scalarFactor m) := by
  obtain ⟨⟨a,A,q,f⟩,⟨b,B,y,e⟩⟩ := finite_zero w.shape ((w.finite_iff h).mpr g) m u v
  have l := w.lower (le_refl 0)
  have j := w.upper 0
  rw [zero_noise h,zero_div] at l
  rw [zero_noise h] at j
  exact ⟨⟨fun i x => a i (l.worst x),A,j.worst q,f⟩,
    fun i x => b i (l.fixed x),B,j.fixed y,e⟩

end
end Channel.Modulus.Gauge
