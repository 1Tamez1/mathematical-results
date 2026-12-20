import Channel.Boundary

/-! Equivalence with an alphabet budget and the actual least sizes. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k M B : ℕ} {L ε δ p T D : ℝ} {μ : Measure (Vec r)}

def minimum (Q : ℕ → Prop) : ℕ := if h : ∃ n, Q n then Nat.find h else 0

def Mp (r k : ℕ) (L ε δ p : ℝ) : ℕ := minimum (Worst r k L ε δ p)

def Mall (r k : ℕ) (L ε δ : ℝ) : ℕ := minimum (AllPoints r k L ε δ)

lemma min_spec {Q : ℕ → Prop} (h : ∃ n, Q n) : Q (minimum Q) :=
  by rw [minimum,dif_pos h]; exact Nat.find_spec h

lemma min_le_code {Q : ℕ → Prop} (h : Q M) : minimum Q ≤ M := by
  rw [minimum,dif_pos (show ∃ n, Q n from ⟨M,h⟩)]
  exact Nat.find_min' _ h

theorem Order.minimum_bounds {Q : ℕ → Prop} (u : Order Q T D) :
    Q (minimum Q) ∧ T ≤ D * minimum Q ∧ (minimum Q:ℝ) ≤ D*T := by
  obtain ⟨low,A,c,b⟩ := u
  have v := min_spec (show ∃ n, Q n from ⟨A,c⟩)
  exact ⟨v,low _ v,(Nat.cast_le.mpr (min_le_code c)).trans b⟩

lemma Pass.enlarge {C : RealCode r k M L} (c : Pass C μ ε δ p) (e : M ≤ B) :
    ∃ G : RealCode r k B L, Pass G μ ε δ p := by
  let f : Fin M → Fin B := Fin.castLE e
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun z : Fin B => z.val) h)
  haveI : Nonempty (Fin M) := ⟨C.digital 0⟩
  let g := Function.invFun f
  have aux : Function.LeftInverse g f := Function.leftInverse_invFun inj
  let G : RealCode r k B L := {
    analog := C.analog, lip := C.lip, bounded := C.bounded
    digital := f ∘ C.digital
    decode := C.decode ∘ g }
  obtain ⟨b,E,h,v,w⟩ := c
  have i : Measurable f := Measurable.of_discrete
  have j : Measurable g := Measurable.of_discrete
  refine ⟨G,⟨i.comp b.digital,b.decode.comp
    ((j.comp measurable_fst).prodMk measurable_snd)⟩,E,h,v,?_⟩
  intro x hx a z hz
  change Within ε x (C.decode (g (f (C.digital x))) z)
  rw [aux _]
  exact w x hx a _ hz

theorem worst_budget :
    Worst r k L ε δ p M ↔
      ∀ ν : Measure (Vec r), Prior ν → ∃ A ≤ M, ∃ C : RealCode r k A L, Pass C ν ε δ p := by
  constructor
  · exact fun h ν v => ⟨M,le_rfl,h ν v⟩
  intro h ν v
  obtain ⟨_,e,_,g⟩ := h ν v
  exact g.enlarge e

theorem Mp_attained (r k : ℕ) (δ : ℝ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (a : 0 ≤ p) :
    Worst r k L ε δ p (Mp r k L ε δ p) := by
  obtain ⟨M,h,_⟩ := digital_only r k δ l u v
  exact min_spec ⟨M,h.worst a⟩

theorem Mall_attained (r k : ℕ) (δ : ℝ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) :
    AllPoints r k L ε δ (Mall r k L ε δ) := by
  obtain ⟨M,h,_⟩ := digital_only r k δ l u v
  exact min_spec ⟨M,h⟩

lemma single_message {Q : ℕ → Prop} (g : Q 1) (l : ∀ M, Q M → (1:ℝ) ≤ M) :
    minimum Q = 1 :=
  le_antisymm (min_le_code g) (by exact_mod_cast l _ (min_spec ⟨1,g⟩))

lemma Pass.point {C : RealCode r k M L} {x : Vec r}
    (c : Pass C (Measure.dirac x) ε δ p) (v : Cube x) (q : p < 1) :
    C.Good ε δ x := by
  obtain ⟨_,E,h,b,g⟩ := c
  apply g x v
  intro hx
  rw [Measure.real,Measure.dirac_apply' _ h,Set.indicator_of_mem hx,Pi.one_apply,
    ENNReal.toReal_one] at b
  exact q.not_ge b

lemma dirac_prior {x : Vec r} (v : Cube x) : Prior (Measure.dirac x) :=
  ⟨inferInstance, by simpa using v⟩

theorem one_code_for_all (C : RealCode r k M L) (a : 0 ≤ p) (q : p < 1) :
    (Legal C ∧ Entire C ε δ) ↔ ∀ ν, Prior ν → Pass C ν ε δ p := by
  constructor
  · exact fun ⟨l,g⟩ _ _ => ⟨l,∅,MeasurableSet.empty,by simpa using a,fun x v _ => g x v⟩
  intro t
  exact ⟨(t _ (uniform_prior r)).1,fun x v => (t _ (dirac_prior v)).point v q⟩

end
end Channel
