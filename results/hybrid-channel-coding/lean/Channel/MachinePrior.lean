import Channel.SelectedUpper

/-! The source may have atoms. Select one of the explicit seeds after
the prior is supplied. The receiver uses the very same map for all seeds. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

open MeasureTheory
open scoped Classical
noncomputable section

variable {D : Machine r k M P ℝ}

def Sound.code (h : Sound D L ε δ p) (t : Fin P) : RealCode r k M L where
  analog := D.wire t
  digital := D.tag t
  decode := D.read
  bounded := h.bound t
  lip := h.lip t

lemma Sound.legal (h : Sound D L ε δ p) (t : Fin P) : Legal (h.code t) :=
  ⟨h.tag t,h.read⟩

theorem Sound.pick (h : Sound D L ε δ p) (μ : Measure (Vec r)) (v : Prior μ) :
    ∃ t, Pass (h.code t) μ ε δ p := by
  let V (t : Fin P) := {x | D.flag t x}
  haveI := v.1
  haveI : Nonempty (Fin P) := ⟨⟨0,h.pos⟩⟩
  have q : ∀ᵐ x ∂μ, hits V x ≤ p * Fintype.card (Fin P) := by
    refine v.2.mono ?_
    intro x g
    rw [Fintype.card_fin]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.risk _ g)
    intro t a
    exact mem_filter.mpr ⟨mem_univ _,inFilter (x:=t) a⟩
  obtain ⟨t,a⟩ := select_set h.flag q
  exact ⟨t,h.legal t,V t,h.flag t,a,fun x u c => h.good t x u (Bool.eq_false_iff.mpr c)⟩

lemma Sound.entire (h : Sound D L ε δ 0) (t : Fin P) : Entire (h.code t) ε δ := by
  intro x v
  apply h.good t x v
  have q := h.risk x v
  rw [zero_mul] at q
  have z : (univ.filter (fun t => D.flag t x)).card = 0 := by
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast q)
  apply Bool.eq_false_iff.mpr
  intro a
  exact notMem_empty t (card_eq_zero.mp z ▸ mem_filter.mpr ⟨mem_univ t,a⟩)

theorem against_volume {C : RealCode (k+m) k M L} (h : RangeOK L ε δ) (v : ε ≤ 1) (e : p ≤ 1/2)
    (b : Pass C (uniform (k+m)) ε δ p) :
    price k m (1/ε) L δ p ≤ overheadFactor k m*M := by
  obtain ⟨G,y⟩ := b.uniform_reliable (meshN k L ε δ)
  exact (Cubical.lower G h v e y).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (factor_ge _ _)) (by positivity))

end

end Channel.Arithmetic
