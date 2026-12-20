import Channel.FullPrice
import Channel.FullUpper
import Channel.Literal

/-! Necessary and sufficient conditions at the projection budget in
every positive target dimension up through the source dimension.
The threshold is an exact minimum when 2qδ is at least one. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

def Matches (r k : ℕ) (L ε δ : ℝ) (Y : ℕ) :=
  Mall r k L ε δ = Y ∧ Mpub r k L ε δ 0 = Y ∧
  Domain.Mvol r k L ε δ 0 = Y ∧ Mp r k L ε δ 0 = Y ∧ Mlot r k L ε δ 0 = Y

lemma transfer (t : 0 < ε) (d : 0 ≤ δ) (l : 1 ≤ L) (a : AllPoints r k L ε δ M)
    (low : ∀ B, UniformBudget r k L ε δ 0 B → M ≤ B) :
    Matches r k L ε δ M := by
  have c := zero_le_one.trans l
  have z : Mall r k L ε δ = M :=
    le_antisymm (min_le_code a) (low _ ((min_spec ⟨_,a⟩).worst le_rfl _ (uniform_prior r)))
  have g := a.lottery c le_rfl
  have h : Mlot r k L ε δ 0 ≤ M := min_le_code g
  have j := min_spec (Q:=Lottery r k L ε δ 0) ⟨_,g⟩
  have w := j.worst t.le d
  have x : Mp r k L ε δ 0 ≤ Mlot r k L ε δ 0 := min_le_code w
  have y := min_spec (Q:=Worst r k L ε δ 0) ⟨_,w⟩
  have b := (Domain.every_law_iff c t.le d).mpr y (Domain.volumeLaw r) (by infer_instance)
  have f : Domain.Mvol r k L ε δ 0 ≤ Mp r k L ε δ 0 := min_le_code b
  have m := min_spec (Q:=Domain.Budget (Domain.volumeLaw r) k L ε δ 0) ⟨_,b⟩
  have u := (Domain.budget_iff (by infer_instance) c t.le d).mp m
  rw [Domain.volumeLaw,Domain.val_project (uniform_prior r)] at u
  have p : M ≤ Domain.Mvol r k L ε δ 0 := low _ u
  unfold Matches
  rw [finite_size_zero]
  exact ⟨z,z,by omega,by omega,by omega⟩

theorem criterion (l : 1 ≤ L) (t : 0 < ε) (v : ε < 1/2) (d : 0 ≤ δ)
    (o : 0 < k) (j : k ≤ r) :
    let Y := perAxis ε ^ (r-k)
    (AllPoints r k L ε δ Y ↔ Allows L ε δ) ∧
    (UniformBudget r k L ε δ 0 Y ↔ Allows L ε δ) ∧
    (Worst r k L ε δ 0 Y ↔ Allows L ε δ) ∧
    (Lottery r k L ε δ 0 Y ↔ Allows L ε δ) ∧
    (FinitePublic r k L ε δ 0 Y ↔ Allows L ε δ) := by
  intro Y
  have c : Allows L ε δ → AllPoints r k L ε δ Y := upper j l t (by linarith)
  have z : UniformBudget r k L ε δ 0 Y → Allows L ε δ := by
    rintro ⟨C,p⟩
    rcases d.eq_or_lt with g|g
    · exact cheap t l d (by simp [← g])
    exact necessary p t v g l o j le_rfl
  have f : Worst r k L ε δ 0 Y → Allows L ε δ := fun b => z (b _ (uniform_prior _))
  have a : AllPoints r k L ε δ Y ↔ Allows L ε δ := ⟨fun b => f (b.worst le_rfl),c⟩
  exact ⟨a,⟨z,fun b => (c b).worst le_rfl _ (uniform_prior _)⟩,
    ⟨f,fun b => (c b).worst le_rfl⟩,⟨fun b => f (b.worst t.le d),
      fun b => (c b).lottery (zero_le_one.trans l) le_rfl⟩,finite_public_zero.trans a⟩

theorem exact (l : 1 ≤ L) (t : 0 < ε) (v : ε < 1/2) (d : 0 < δ)
    (o : 0 < k) (j : k ≤ r) (s : 1 ≤ (perAxis ε:ℝ)*(2*δ)) :
    let Y := perAxis ε ^ (r-k)
    Y ≤ Domain.Mvol r k L ε δ 0 ∧
    (Domain.Mvol r k L ε δ 0 = Y ↔ Allows L ε δ) ∧
    (Matches r k L ε δ Y ↔ Allows L ε δ) := by
  intro Y
  have g : ∀ B, UniformBudget r k L ε δ 0 B → Y ≤ B := by
    rintro B ⟨C,a⟩
    exact lower a t d j s
  have c := zero_le_one.trans l
  have a := Mall_attained r k δ l t (by linarith)
  have h := (Domain.every_law_iff c t.le d.le).mpr (a.worst le_rfl) (Domain.volumeLaw r)
    (by infer_instance)
  have z : Domain.Budget (Domain.volumeLaw r) k L ε δ 0 (Domain.Mvol r k L ε δ 0) :=
    min_spec ⟨_,h⟩
  have w := (Domain.budget_iff (by infer_instance) c t.le d.le).mp z
  have u : UniformBudget r k L ε δ 0 (Domain.Mvol r k L ε δ 0) := by
    unfold Domain.volumeLaw at w
    rw [Domain.val_project (uniform_prior r)] at w
    exact w
  have q : Allows L ε δ → Matches r k L ε δ Y := fun b =>
    transfer t d.le l (upper j l t (by linarith) b) g
  have b : Domain.Mvol r k L ε δ 0 = Y → Allows L ε δ := fun z =>
    (criterion l t v d.le o j).2.1.mp (by rw [z] at u; exact u)
  exact ⟨g _ u,⟨b,fun y => (q y).2.2.1⟩,⟨fun y => b y.2.2.1,q⟩⟩

end
end Channel.Saturation
