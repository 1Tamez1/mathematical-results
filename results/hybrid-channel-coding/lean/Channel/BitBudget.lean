import Channel.Conclusion

/-! Operational length-b messages and the exact equivalence with a
budget of 2^b symbols. Extra labels may be unused. -/
namespace Channel.Domain
open MeasureTheory
noncomputable section

variable {r k M H b : ℕ} {L ε δ p : ℝ} {ν : Measure (X r)}

def strings (b : ℕ) : Fin (2^b) ≃ (Fin b → Fin 2) :=
  (Fintype.equivFinOfCardEq (α:=Fin b → Fin 2) (by simp)).symm

lemma extend (C : Code r k M L) (a : M ≤ H) :
    ∃ B : Code r k H L, B.signal = C.signal ∧ ∀ x w,
      B.decoder (B.message x,w) = C.decoder (C.message x,w) := by
  let f : Fin M → Fin H := Fin.castLE a
  have t : Function.Injective f :=
    fun _ _ e => Fin.ext (congrArg (fun z : Fin H => z.val) e)
  haveI : Nonempty (Fin M) := ⟨C.message (project 0)⟩
  let g := Function.invFun f
  have v : Function.LeftInverse g f := Function.leftInverse_invFun t
  have i : Measurable f := Measurable.of_discrete
  have j : Measurable g := Measurable.of_discrete
  let B : Code r k H L := {
    signal := C.signal, speed := C.speed
    message := f ∘ C.message
    decoder := fun z => C.decoder (g z.1,z.2)
    tag := i.comp C.tag
    table := C.table.comp ((j.comp measurable_fst).prodMk measurable_snd) }
  exact ⟨B,rfl,fun x w => congrArg (fun u => C.decoder (u,w)) (v (C.message x))⟩

lemma copy (C : Code r k M L) (a : M ≤ H) :
    ∃ B : Code r k H L, ∀ x, Good C ε δ x → Good B ε δ x := by
  obtain ⟨B,t,h⟩ := extend C a
  refine ⟨B,fun x v w g => ?_⟩
  rw [t,h]
  exact v w g

lemma Everywhere.grow (u : Everywhere r k L ε δ M) (a : M ≤ H) :
    Everywhere r k L ε δ H := by
  obtain ⟨C,v⟩ := u
  obtain ⟨B,g⟩ := copy (ε:=ε) (δ:=δ) C a
  exact ⟨B,fun x => g x (v x)⟩

lemma Budget.grow (u : Budget ν k L ε δ p M) (a : M ≤ H) :
    Budget ν k L ε δ p H := by
  obtain ⟨C,G,t,b,v⟩ := u
  obtain ⟨B,g⟩ := copy (ε:=ε) (δ:=δ) C a
  exact ⟨B,G,t,b,fun x hx => g x (v x hx)⟩

lemma ForEveryLaw.grow (u : ForEveryLaw r k L ε δ p M) (a : M ≤ H) :
    ForEveryLaw r k L ε δ p H := fun _ h => (u _ h).grow a

lemma budget {Q : ℕ → Prop} (d : IsLeast {x | Q x} M)
    (e : ∀ {i j}, Q i → i ≤ j → Q j) :
    Q H ↔ M ≤ H := ⟨fun u => d.2 u,fun a => e d.1 a⟩

theorem binary (r k b : ℕ) (h : Admissible L ε δ p) :
    (Everywhere r k L ε δ (2^b) ↔ Nat.clog 2 (Mall r k L ε δ) ≤ b) ∧
    (ForEveryLaw r k L ε δ p (2^b) ↔ Nat.clog 2 (Mp r k L ε δ p) ≤ b) ∧
    (Budget (volumeLaw r) k L ε δ p (2^b) ↔ Nat.clog 2 (Mvol r k L ε δ p) ≤ b) := by
  obtain ⟨a,w,v,_⟩ := sizes r k h
  simp only [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact ⟨budget a (fun u e => u.grow e),budget w (fun u e => u.grow e),
    budget v (fun u e => u.grow e)⟩

end
end Channel.Domain
