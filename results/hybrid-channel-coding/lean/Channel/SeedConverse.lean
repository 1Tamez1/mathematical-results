import Channel.WaistCode
import Channel.FiniteSeed

/-! Any finite collection of seeds of total mass greater than the
allowed failure probability covers the whole cube. Concatenation and
the single-fiber estimate force an all-points tail in the joint dimension.
This direction uses actual success, without any selection hypothesis. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {ι : Type} {r k M P b : ℕ} {L ε δ p : ℝ}

def join [Fintype ι] (k : ℕ) : ι × Fin k ≃ Fin (Fintype.card ι * k) :=
  Fintype.equivFinOfCardEq (by simp)

theorem cover [Fintype ι] (F : ι → RealCode r k M L)
    (l : 0 ≤ L) (u : 0 < ε) (d : 0 ≤ δ)
    (a : ∀ x, Cube x → ∃ i, (F i).Good ε δ x) :
    (1/ε)^(r-Fintype.card ι*k) ≤
      Waist.constant r (Fintype.card ι*k) * (Fintype.card ι * (M:ℝ)) := by
  let c := Fintype.card ι
  let e := join (ι:=ι) k
  let m := join (ι:=ι) M
  let f (x : Vec r) (j : Fin (c*k)) :=
    (F (e.symm j).1).analog x (e.symm j).2
  let y (i : ι) (z : Vec (c*k)) : Vec k := fun j => z (e (i,j))
  let G (t : Fin (c*M)) (z : Vec (c*k)) :=
    (F (m.symm t).1).decode (m.symm t).2 (y (m.symm t).1 z)
  have fcont : ContinuousOn f (unitBox r) :=
    continuousOn_pi.mpr fun j => (continuous_apply _).comp_continuousOn
      (analog_lipschitz (F (e.symm j).1) l).continuousOn
  rw [← Nat.cast_mul]
  apply Waist.continuous_code fcont u G
  intro x v
  obtain ⟨i,t⟩ := a x v
  refine ⟨m (i,(F i).digital x),?_⟩
  have eq : y i (f x) = (F i).analog x := by funext j; simp [y,f]
  simp only [G,Equiv.symm_apply_apply,eq]
  exact (within_dist u.le).mp (t _ (Within.self _ d))

theorem heavy [MeasurableSpace ι] {ρ : Measure ι} [IsProbabilityMeasure ρ]
    {F : ι → RealCode r k M L} (a : Actual F ρ ε δ p)
    (l : 0 ≤ L) (u : 0 < ε) (d : 0 ≤ δ)
    (S : Finset ι) (w : p < ρ.real S) :
    (1/ε)^(r-S.card*k) ≤ Waist.constant r (S.card*k) * (S.card * (M:ℝ)) := by
  have t (x : Vec r) (v : Cube x) : ∃ i : S, (F i.val).Good ε δ x := by
    by_contra! h
    exact w.not_ge ((measureReal_mono (show (↑S : Set ι) ⊆ {i | ¬ (F i).Good ε δ x}
      from fun i hi => h ⟨i,hi⟩)).trans (a x v))
  simpa only [Fintype.card_coe] using cover (fun i : S => F i.val) l u d t

def allowance (p : ℝ) (P : ℕ) := ⌊p*(P:ℝ)⌋₊

lemma allowance_spec (v : 0 < P) (q : 0 ≤ p) (e : p < 1) :
    (allowance p P:ℝ) ≤ p*P ∧ p*P < ((allowance p P+1:ℕ):ℝ) ∧ allowance p P+1 ≤ P := by
  have g : p*(P:ℝ) < P := mul_lt_of_lt_one_left (by positivity) e
  exact ⟨Nat.floor_le (by positivity),by simpa [allowance] using Nat.lt_floor_add_one (p*(P:ℝ)),
    Nat.succ_le_of_lt (by exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ p*(P:ℝ))).trans_lt g)⟩

lemma needed {F : Fin P → RealCode r k M L} (v : 0 < P) (a : Public ε δ p F)
    (q : 0 ≤ p) (e : p < 1) (l : 0 ≤ L) (u : 0 < ε) (d : 0 ≤ δ) :
    let c := allowance p P+1
    (1/ε)^(r-c*k) ≤ Waist.constant r (c*k) * (c * (M:ℝ)) := by
  obtain ⟨_,g,f⟩ := allowance_spec v q e
  let add := Fin.castLE f
  have w := cover (fun i => F (add i)) l u d
  rw [Fintype.card_fin] at w
  apply w
  intro x hx
  by_contra! h
  have b := Finset.card_le_card_of_injOn add (s:=univ)
    (t:=univ.filter fun i => ¬(F i).Good ε δ x)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,h i⟩) (Fin.castLE_injective f).injOn
  rw [card_univ,Fintype.card_fin] at b
  exact g.not_ge ((Nat.cast_le.mpr b).trans (a x hx))

def loss (r : ℕ) := max 1 ((∑ i ∈ range (r+1), Waist.constant r i) * r)

lemma loss_one (r : ℕ) : 1 ≤ loss r := le_max_left _ _

lemma bound {c : ℕ} (a : 0 < k) (v : (1:ℝ) ≤ M)
    (w : (1/ε)^(r-c*k) ≤ Waist.constant r (c*k) * (c * (M:ℝ))) :
    (1/ε)^(r-c*k) ≤ loss r * M := by
  rcases le_total r (c*k) with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (loss_one _) v
  have b : c ≤ r := (Nat.le_mul_of_pos_right c a).trans h
  have g : Waist.constant r (c*k) ≤ ∑ i ∈ range (r+1), Waist.constant r i :=
    single_le_sum (f:=Waist.constant r) (fun _ _ => by unfold Waist.constant; positivity)
      (mem_range.mpr (by omega))
  rw [← mul_assoc] at w
  exact w.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul g (Nat.cast_le.mpr b) (by positivity)
      (by unfold Waist.constant; positivity)).trans (le_max_right _ _)) (by positivity))

theorem uniform_lower {F : Fin P → RealCode r k M L} (v : 0 < P) (a : Public ε δ p F)
    (q : 0 ≤ p) (e : p < 1) (l : 0 ≤ L) (u : 0 < ε) (d : 0 ≤ δ) (o : 0 < k) :
    (1/ε)^(r-(allowance p P+1)*k) ≤ loss r * M :=
  bound o (code_one (F ⟨0,v⟩)) (needed v a q e l u d)

end
end Channel.Seed
