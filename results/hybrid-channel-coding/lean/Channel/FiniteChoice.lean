import Channel.Compatible
import Channel.Receiver

/-! A pointwise successful choice from a finite set of actions admits
a Borel selector, even for an uncountable set of corruptions. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    {V : Set A} {r k M : ℕ} {u : A → X r} {ε δ L : ℝ} {f : A → Vec k}

open Finset

omit [StandardBorelSpace A] in
lemma finite_profile (i : Fin M) (E : Fin M → Set A) (m : ∀ j, MeasurableSet (E j))
    (h : ∀ x ∈ V, ∃ j, x ∉ E j) :
    ∃ b : A → Fin M, Measurable b ∧ ∀ x ∈ V, x ∉ E (b x) := by
  let v (x : A) (j : Fin M) := if x ∈ E j then false else true
  have t : Measurable v := measurable_pi_lambda _ fun j =>
    measurable_const.ite (m j) measurable_const
  let pick (w : Fin M → Bool) := if a : ∃ j, w j then a.choose else i
  refine ⟨pick ∘ v,(show Measurable pick from Measurable.of_discrete).comp t,?_⟩
  intro x hx
  obtain ⟨j,g⟩ := h x hx
  have z : ∃ j, v x j := ⟨j,by simp [v,g]⟩
  have y : v x (pick (v x)) := by simpa only [pick,dif_pos z] using z.choose_spec
  simpa [v] using y

lemma one_fewer (i : Fin M) {s : Set (Fin M)} (g : i ∉ s) :
    (coins M).real s ≤ (M-1:ℝ)/M := by
  have a : 0 < (M:ℝ) := by exact_mod_cast i.pos
  have b : (univ.filter (fun j => j ∈ s)) ⊆ univ.erase i := by
    intro j h
    exact mem_erase.mpr ⟨fun z => g (z ▸ inFilter (x:=j) h),mem_univ _⟩
  rw [coins_real]
  apply div_le_div_of_nonneg_right _ a.le
  have t := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card b)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_sub i.pos,
    Nat.cast_one] at t
  exact t

theorem finite_choice {good : Fin M → A → Prop} (i : Fin M) (b : Observed V good k ε δ)
    (h : ∀ x ∈ V, ∃ j, good j x) :
    ∃ t : A → Fin M, Measurable t ∧ ∀ x ∈ V, good (t x) x := by
  have a : (1:ℝ) ≤ M := by exact_mod_cast i.pos
  have q : 0 ≤ (M-1:ℝ)/M := div_nonneg (sub_nonneg.mpr a) (by positivity)
  haveI := coins_prob i.pos
  have c : ProductCertificate V good (coins M) ((M-1:ℝ)/M) := by
    apply (b.product q).mp
    intro x hx
    obtain ⟨j,o⟩ := h x hx
    exact one_fewer j (fun f => f o)
  obtain ⟨E,m,g,u⟩ := c.finite i.pos
  have t (x : A) (_ : x ∈ V) : ∃ j, x ∉ E j := by
    by_contra! p
    have v := u x
    have y : hits E x = M := by simp [hits,p]
    rw [y,div_mul_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)] at v
    linarith
  obtain ⟨tag,f,z⟩ := finite_profile i E m t
  exact ⟨tag,f,fun x hx => g _ x hx (z x hx)⟩

end
end Channel.Domain
