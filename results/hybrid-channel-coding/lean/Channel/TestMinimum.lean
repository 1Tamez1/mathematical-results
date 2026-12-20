import Channel.FiniteSeed

/-! Theorem 10 in terms of actual minima. A finite seed can be required
to have Borel failure certificates or merely jointly measurable rules. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n r k m M P : ℕ} {L ε δ p : ℝ} {C : RealCode r k M L}

lemma pass_test_iff : Pass C (grid n r) ε δ p ↔ Legal C ∧ C.Reliable n ε δ p := by
  refine ⟨fun h => ⟨h.1,h.grid_reliable⟩,?_⟩
  rintro ⟨b,U,t,g⟩
  let R := Set.range (sample (n:=n) (r:=r))
  let E := (sample '' (U : Set (Point n r))) ∪ Rᶜ
  have a : MeasurableSet E := (U.finite_toSet.image sample).measurableSet.union
    (Set.finite_range _).measurableSet.compl
  have e : missed n E = U := by
    ext x
    have h : sample x ∈ R := ⟨x,rfl⟩
    simp [missed,E,h,sample_inj.eq_iff]
  refine ⟨b,E,a,by rwa [grid_rate n a,e],?_⟩
  intro x hx z
  by_cases h : x ∈ Set.range (sample (n:=n) (r:=r))
  · obtain ⟨i,rfl⟩ := h
    exact g i (fun v => z (Or.inl ⟨i,v,rfl⟩))
  exact False.elim (z (Or.inr h))

def FinitePublic (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (P : ℕ), 0 < P ∧ ∃ F : Fin P → RealCode r k M L,
    (∀ i, Legal (F i)) ∧ Public ε δ p F

def Test (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ C : RealCode r k M L, Pass C (grid (meshN k L ε δ) r) ε δ p

lemma Shared.finite_public (g : Shared r k L ε δ p M P) :
    FinitePublic r k L ε δ p M := ⟨P,g.1,g.public⟩

lemma FinitePublic.lottery (l : 0 ≤ L) (g : FinitePublic r k L ε δ p M) :
    Lottery r k L ε δ p M := by
  obtain ⟨P,v,F,t,b⟩ := g
  refine ⟨Fin P,inferInstance,inferInstance,coins P,F,coins_prob v,
    Joint.of_countable l t,fun x hx => ?_⟩
  rw [coins_real,div_le_iff₀ (by exact_mod_cast v : (0:ℝ) < P)]
  refine le_trans ?_ (b x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  simpa only [mem_filter,Set.mem_setOf_eq] using hi

def MG (r k : ℕ) (L ε δ p : ℝ) := minimum (Test r k L ε δ p)
def Mpub (r k : ℕ) (L ε δ p : ℝ) := minimum (FinitePublic r k L ε δ p)
def Mlot (r k : ℕ) (L ε δ p : ℝ) := minimum (Lottery r k L ε δ p)

lemma test_attained (r k : ℕ) (h : Admissible L ε δ p) :
    Test r k L ε δ p (MG r k L ε δ p) := by
  exact min_spec ⟨_,Mp_attained r k δ h.slope h.acc h.coarse h.risk _ (grid_prior _ _)⟩

lemma test_le_worst (r k : ℕ) (h : Admissible L ε δ p) :
    MG r k L ε δ p ≤ Mp r k L ε δ p :=
  min_le_code (Q:=Test r k L ε δ p)
    (Mp_attained r k δ h.slope h.acc h.coarse h.risk _ (grid_prior _ _))

theorem theorem_ten (k m : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) :
    let G := MG (k+m) k L ε δ p
    let B := Mp (k+m) k L ε δ p
    let R := Mlot (k+m) k L ε δ p
    let U := Mpub (k+m) k L ε δ p
    let D := comparison k m
    G ≤ B ∧ B ≤ R ∧ R ≤ U ∧ (U:ℝ) ≤ D*G ∧
    ∃ A P, Shared (k+m) k L ε δ p A P ∧ p*P ≤ D ∧ (A:ℝ) ≤ D*G ∧
      (p = 0 → Shared (k+m) k L ε δ p A 1) := by
  obtain ⟨C,c⟩ := test_attained (k+m) k h
  obtain ⟨A,P,f,_,v,w,e⟩ := test_law_borel C ⟨h.slope,h.acc,d,h.bounded⟩
    h.coarse h.risk h.half c.grid_reliable
  have u := min_spec (Q:=FinitePublic (k+m) k L ε δ p) ⟨A,f.finite_public⟩
  have a := u.lottery (zero_le_one.trans h.slope)
  have y := min_spec (Q:=Lottery (k+m) k L ε δ p) ⟨_,a⟩
  exact ⟨test_le_worst _ _ h,min_le_code (y.worst h.acc.le h.noise),min_le_code a,
    (Nat.cast_le.mpr (min_le_code f.finite_public)).trans w,
    A,P,f,v,w,fun z => (e z).shared h.risk⟩

end
end Channel
