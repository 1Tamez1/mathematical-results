import Channel.FairMenu
import Channel.FairBins
import Channel.PolicyPrior

/-! Any supplied seed law meeting the single-point cap can be recoded.
The Borel recoding is fixed before inputs, source priors and observations. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {r k M P j : ℕ} {L ε δ p : ℝ} {F : Y → Code r k M L}

lemma Pointwise.heavy (w : Pointwise F ρ ε δ p) {y : Y} (t : p < ρ.real {y}) :
    ∀ x, Good (F y) ε δ x := by
  intro x
  by_contra v
  exact t.not_ge ((measureReal_mono (Set.singleton_subset_iff.mpr v)).trans (w x))

theorem heavy_source (l : 0 ≤ L) (q : 0 ≤ p) (e : ∃ y, p < ρ.real {y}) :
    (PublicBudget ρ r k L ε δ p M ↔ Everywhere r k L ε δ M) ∧
    (PrivateWith ρ r k L ε δ p M ↔ Everywhere r k L ε δ M) := by
  obtain ⟨y,h⟩ := e
  have t : PublicBudget ρ r k L ε δ p M → Everywhere r k L ε δ M := by
    rintro ⟨G,_,w⟩
    exact ⟨G y,w.heavy h⟩
  exact ⟨⟨t,fun w => (w.privateWith l q _).public⟩,
    ⟨fun w => t w.public,fun w => w.privateWith l q _⟩⟩

theorem PublicBudget.atom (a : PublicBudget ρ r k L ε δ p M)
    (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (z : M < Mall r k L ε δ) :
    ∀ y, ρ.real {y} ≤ p := by
  obtain ⟨G,_,w⟩ := a
  exact fun y => le_of_not_gt (fun b => z.not_ge (min_le_code
    ((everywhere_iff l u d).mp ⟨G y,w.heavy b⟩)))

lemma short_events (t : 0 < p) (q : p ≤ 1) (r j : ℕ) {s : Set (Fin (seedCount r j p))}
    (z : j ≤ r) (u : (coins (seedCount r j p)).real s ≤ p) :
    (univ.filter (fun i => i ∈ s)).card ≤ r.choose j := by
  have v := seed_positive t z
  rw [coins_real,div_le_iff₀ (by positivity : 0 < (seedCount r j p:ℝ))] at u
  have w : (seedCount r j p:ℝ) < r.choose j / p + 1 := Nat.ceil_lt_add_one (by positivity)
  have f := mul_lt_mul_of_pos_left w t
  rw [mul_add,mul_div_cancel₀ _ t.ne',mul_one] at f
  apply Nat.le_of_lt_succ
  exact_mod_cast u.trans_lt (f.trans_le (add_le_add (le_refl _) q))

theorem SeedMenu.recode [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (v : SeedMenu r k (p/2) P) (t : 0 < p) (q : p ≤ 1)
    (a : ∀ y, ρ.real {y} ≤ p/seedCap r k) :
    ∃ g : Y → Fin P, Measurable g ∧
      ∀ s : Set (Fin P), (coins P).real s ≤ p/2 → ρ.real (g ⁻¹' s) ≤ p := by
  rcases v with rfl|⟨j,b,z,rfl⟩
  · haveI := coins_prob Nat.one_pos
    refine ⟨fun _ => 0,measurable_const,fun s w => ?_⟩
    have e : (0 : Fin 1) ∉ s := by
      intro c
      have u := (measureReal_mono (Set.singleton_subset_iff.mpr c)).trans w
      rw [coins_atom,Nat.cast_one,inv_one] at u
      linarith
    simpa [Set.preimage,e] using t.le
  let C : ℝ := r.choose j
  have jpos : 0 < C := by dsimp only [C]; exact_mod_cast Nat.choose_pos z
  have v := seed_positive (half_pos t) z
  have h : 1/(seedCount r j (p/2):ℝ) ≤ p/C/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (seedCount r j (p/2):ℝ)),div_right_comm,
      div_mul_eq_mul_div,le_div_iff₀ jpos,one_mul]
    exact seed_lower (half_pos t) r j
  have l (y) : ρ.real {y} ≤ p/C :=
    (a y).trans (div_le_div_of_nonneg_left t.le jpos (by dsimp only [C]; exact_mod_cast cap_choose r b))
  obtain ⟨g,m,y⟩ := Seed.balance ρ v h l
  refine ⟨g,m,fun s w => (y s).trans ?_⟩
  have f := short_events (half_pos t) (by linarith) r j z w
  exact (mul_le_mul_of_nonneg_right (show (↑_ : ℝ) ≤ C from Nat.cast_le.mpr f)
    (by positivity : 0 ≤ p/C)).trans_eq (mul_div_cancel₀ _ jpos.ne')

lemma PrivateWith.recode [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (v : SeedMenu r k (p/2) P) (t : 0 < p) (q : p ≤ 1)
    (a : ∀ y, ρ.real {y} ≤ p/seedCap r k)
    (w : PrivateWith (coins P) r k L ε δ (p/2) M) :
    PrivateWith ρ r k L ε δ p M := by
  obtain ⟨g,m,x⟩ := v.recode ρ t q a
  obtain ⟨G,c,d,h⟩ := w
  exact ⟨_,c.change m,fun i j => d (g i) (g j),fun z => x _ (h z)⟩

end
end Channel.Domain
