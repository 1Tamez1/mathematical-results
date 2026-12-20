import Channel.FairSeed
import Channel.BitCost

/-! A fixed number of independent fair bits, without rejection sampling.
The integer budgets include the empty string and exact ties. -/
namespace Channel.Domain
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

def fair (b : ℕ) : Measure (Fin b → Fin 2) :=
  Measure.pi (fun _ : Fin b => coins 2)

instance fair_prob (b : ℕ) : IsProbabilityMeasure (fair b) := by
  haveI := coins_prob (show 0 < 2 by decide)
  unfold fair
  infer_instance

variable {b r k M : ℕ} {L ε δ p : ℝ}

lemma fair_atom (y : Fin b → Fin 2) : (fair b).real {y} = 1/(2:ℝ)^b := by
  have e : ({y} : Set (Fin b → Fin 2)) = Set.univ.pi (fun i => {y i}) := by
    ext z
    simp [Set.mem_pi,funext_iff]
  haveI := coins_prob (show 0 < 2 by decide)
  rw [Measure.real,e,fair,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [← Measure.real_def,coins_atom,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_ofNat,inv_pow,one_div]

lemma fair_cap (b r k : ℕ) (t : 0 < p) :
    (∀ y, (fair b).real {y} ≤ p/seedCap r k) ↔ ceilLog (seedCap r k/p) ≤ b := by
  have u : 0 < (seedCap r k:ℝ) := by exact_mod_cast cap_pos r k
  have e : 1/(2:ℝ)^b ≤ p/seedCap r k ↔ ceilLog (seedCap r k/p) ≤ b := by
    rw [div_le_div_iff₀ (by positivity) u,one_mul,ceilLog_le,div_le_iff₀' t]
  simp only [fair_atom,e,forall_const]

lemma fair_length (r k : ℕ) (t : 0 < p) :
    ceilLog (1/p) ≤ ceilLog (seedCap r k/p) ∧
    ceilLog (seedCap r k/p) ≤ ceilLog (1/p) + ceilLog (seedCap r k) ∧
    ceilLog (seedCap r k) ≤ r := by
  refine ⟨?_,?_,?_⟩
  · exact ceilLog_le.mpr ((div_le_div_of_nonneg_right
      (show (1:ℝ) ≤ seedCap r k by exact_mod_cast cap_pos r k) t.le).trans (ceilLog_le.mp le_rfl))
  · rw [add_comm]
    exact log_add (by positivity) (le_of_eq (by ring))
  rw [ceilLog_le]
  exact_mod_cast cap_pow r k

theorem fair_lower (h : Admissible L ε δ p)
    (w : PublicBudget (fair b) r k L ε δ p M) (z : M < Mall r k L ε δ) :
    0 < p ∧ ceilLog (1/p) ≤ b := by
  have a := w.atom (zero_le_one.trans h.slope) h.acc.le h.noise z (fun _ => 0)
  rw [fair_atom] at a
  have v := lt_of_lt_of_le (by positivity : 0 < 1/(2:ℝ)^b) a
  rw [ceilLog_le,div_le_iff₀' v]
  exact ⟨v,(div_le_iff₀ (by positivity)).mp a⟩

theorem fair_zero (b r k M : ℕ) (l : 0 ≤ L) :
    (PublicBudget (fair b) r k L ε δ 0 M ↔ Everywhere r k L ε δ M) ∧
    (PrivateWith (fair b) r k L ε δ 0 M ↔ Everywhere r k L ε δ M) :=
  heavy_source l le_rfl ⟨fun _ => 0,by rw [fair_atom]; positivity⟩

theorem fair_upper (b r k : ℕ) (h : Admissible L ε δ p) (t : 0 < p)
    (v : ceilLog (seedCap r k/p) ≤ b) :
    ∃ M, PrivateWith (fair b) r k L ε δ p M ∧
      (M:ℝ) ≤ lightCost r k * riskPrice r k (1/ε) L δ p :=
  light_upper _ _ _ h ((fair_cap b r k t).mpr v)

theorem fair_order (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p, Admissible L ε δ p → 0 < p → ∀ b,
      ceilLog (seedCap r k/p) ≤ b →
      let T := riskPrice r k (1/ε) L δ p
      Order (PublicBudget (fair b) r k L ε δ p) T D ∧
      Order (PrivateWith (fair b) r k L ε δ p) T D := by
  obtain ⟨D,v,w⟩ := light_sources r k
  exact ⟨D,v,fun L ε δ p h t b e => w _ _ L ε δ p h ((fair_cap b r k t).mpr e)⟩

theorem fair_test (b r k : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) (t : 0 < p)
    (v : ceilLog (seedCap r k/p) ≤ b) :
    let G := MG r k L ε δ p
    let B := Mp r k L ε δ p
    let D := lightCost r k * factor r k
    G ≤ B ∧ (∀ M, PublicBudget (fair b) r k L ε δ p M → B ≤ M) ∧
      ∃ M, PrivateWith (fair b) r k L ε δ p M ∧ (M:ℝ) ≤ D*G :=
  light_test _ _ _ h d ((fair_cap b r k t).mpr v)

end
end Channel.Domain
