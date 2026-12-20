import Channel.CoverTable

/-! Quantifiers with a previously fixed wire. Only the tag, receiver
and Borel success certificate may be chosen after the prior. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

open Finset

def Single (f : X r → X k) (ν : Measure (X r)) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (C : Code r k M L) (G : Set (X r)), C.signal = f ∧ MeasurableSet G ∧
    1-p ≤ ν.real G ∧ ∀ x ∈ G, Good C ε δ x

def onList {n : ℕ} (v : Fin n → X r) := (coins n).map v

def Laws (f : X r → X k) (L ε δ p : ℝ) (M : ℕ) :=
  ∀ ν : Measure (X r), IsProbabilityMeasure ν → Single f ν L ε δ p M

def Lists (f : X r → X k) (L ε δ p : ℝ) (M : ℕ) :=
  ∀ (n : ℕ), 0 < n → ∀ v : Fin n → X r, Single f (onList v) L ε δ p M

def Full (f : X r → X k) (L ε δ : ℝ) (M : ℕ) :=
  ∃ C : Code r k M L, C.signal = f ∧ ∀ x, Good C ε δ x

lemma Full.laws (a : Full f L ε δ M) (q : 0 ≤ p) : Laws f L ε δ p M := by
  obtain ⟨C,c,h⟩ := a
  refine fun ν v => ⟨C,Set.univ,c,MeasurableSet.univ,?_,fun x _ => h x⟩
  rw [measureReal_univ_eq_one]
  exact sub_le_self _ q

lemma Laws.lists (a : Laws f L ε δ p M) : Lists f L ε δ p M := by
  intro n b v
  have t : Measurable v := Measurable.of_discrete
  exact a _ (Query.prob_map (coins_prob b) t)

lemma Lists.speed (a : Lists f L ε δ p M) : ∀ x y, dist (f x) (f y) ≤ L*dist x y := by
  obtain ⟨C,_,rfl,_⟩ := a 1 Nat.one_pos fun _ => project 0
  exact C.speed

lemma Lists.pos (a : Lists f L ε δ p M) : 0 < M := by
  obtain ⟨C,_⟩ := a 1 Nat.one_pos fun _ => project 0
  exact (C.message (project 0)).pos

lemma Single.at_reading {n : ℕ} {v : Fin n → X r} (b : 0 < n)
    (a : Single f (onList v) L ε δ p M) (g : ∀ i, v i ∈ room f δ y) :
    ∃ (T : Table r M) (S : Finset (Fin n)), (1-p)*n ≤ (S.card:ℝ) ∧
      ∀ i ∈ S, ∃ j, dist (v i) (T j) ≤ ε := by
  obtain ⟨C,G,c,m,u,h⟩ := a
  rw [onList,← Query.prob_event (show Measurable v from Measurable.of_discrete) m,coins_real,
    le_div_iff₀ (by positivity : (0:ℝ) < n)] at u
  refine ⟨fun j => C.decoder (j,y),_,u,fun i hi => ⟨C.message (v i),?_⟩⟩
  have z : dist (C.signal (v i)).val y ≤ δ := c.symm ▸ (g i)
  rw [dist_comm,dist_eq_norm] at z
  have t := h (v i) (inFilter (x:=i) hi) (y-(C.signal (v i)).val) z
  rw [add_sub_cancel,← dist_eq_norm,dist_comm] at t
  exact t

lemma Single.pack {n : ℕ} {v : Fin n → X r} (b : 0 < n)
    (a : Single f (onList v) L ε δ p M) (g : ∀ i, v i ∈ room f δ y)
    (t : ∀ i j, dist (v i) (v j) ≤ 2*ε → i = j) : (1-p)*n ≤ M := by
  obtain ⟨T,S,h,w⟩ := a.at_reading b g
  choose i u using fun j : S => w _ j.property
  have d : Function.Injective i := by
    intro x z q
    have e := u x
    rw [q] at e
    exact Subtype.ext (t _ _ (by rw [two_mul]; exact
      (dist_triangle_right _ _ _).trans (add_le_add e (u z))))
  exact h.trans (Nat.cast_le.mpr (by simpa using Fintype.card_le_of_injective i d))

lemma Single.each {n : ℕ} {v : Fin n → X r} (b : 0 < n)
    (a : Single f (onList v) L ε δ 0 M) (g : ∀ i, v i ∈ room f δ y) :
    ∃ T : Table r M, ∀ i, ∃ j, dist (v i) (T j) ≤ ε := by
  obtain ⟨T,S,h,w⟩ := a.at_reading b g
  simp only [sub_zero,one_mul,Nat.cast_le] at h
  have e : S = univ := eq_univ_of_card S (le_antisymm (card_le_univ S) (by simpa using h))
  exact ⟨T,fun i => w i (by rw [e]; exact mem_univ _)⟩

end
end Channel.Fixed
