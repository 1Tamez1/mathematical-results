import Proof.Fourier

/-! Transform a short-relation bound into the two Fourier estimates
at any later subspace. Additional rows can depend on previous outcomes. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real
open scoped Classical
noncomputable section

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    {A : Matrix X X ℤ} {P : Finset X} {m L l : ℕ}

omit [DecidableEq X] in
lemma annihilator (V : Submodule K (X → K)) :
    ∃ U : Submodule K (X → K), Fintype.card X ≤ finrank K U + finrank K V ∧
      ∀ v ∈ U, V ≤ orth v := by
  let B := Module.finBasis K V
  let C : Matrix (Fin (finrank K V)) X K := of fun i => (B i).val
  refine ⟨LinearMap.ker C.mulVecLin,?_,?_⟩
  · have rank := C.rank_le_card_height
    rw [Fintype.card_fin] at rank
    have eq := C.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at eq
    change finrank K (LinearMap.range C.mulVecLin) ≤ finrank K V at rank
    omega
  intro v hv w hw
  have q : Submodule.span K (Set.range B) ≤ (orth v).comap V.subtype := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hv) i
  rw [B.span_eq] at q
  exact q (show (⟨w,hw⟩ : V) ∈ (⊤ : Submodule K V) from Submodule.mem_top)

omit [DecidableEq X] in
lemma many_normals (V : Submodule K (X → K)) (sub : rows K A P ≤ V)
    (short : finrank K (shortSpan K A P m) < L)
    (room : finrank K V + L + l ≤ Fintype.card X) :
    ∃ U : Submodule K (X → K), l < finrank K U ∧
      (∀ v ∈ U, V ≤ orth v) ∧ ∀ v ∈ U, v ≠ 0 → m ≤ (supp v).card := by
  obtain ⟨W,d,t⟩ := annihilator V
  obtain ⟨Y,h⟩ := Submodule.exists_isCompl (shortSpan K A P m)
  refine ⟨W ⊓ Y,?_,fun v hv => t v hv.1,?_⟩
  · have a := finrank_add_eq_of_isCompl h
    have b := finrank_sup_add_finrank_inf_eq W Y
    have c := (W ⊔ Y).finrank_le
    rw [finrank_pi] at a c
    omega
  intro v hv ne
  by_contra! p
  apply ne
  exact Submodule.disjoint_def.mp h.disjoint v
    (subset_span (show relation K A P v ∧ (supp v).card < m from
      ⟨rows_le.mp (sub.trans (t v hv.1)),p⟩)) hv.2

omit [DecidableEq X] in
lemma equations (V U : Submodule K (X → K))
    (ort : ∀ v ∈ U, V ≤ orth v) (mind : ∀ v ∈ U, v ≠ 0 → m ≤ (supp v).card) :
    ∃ Q : Matrix (Fin (finrank K U)) X K, (∀ x ∈ V, Q *ᵥ x = 0) ∧
      ∀ a : Fin (finrank K U) → K, a ≠ 0 → m ≤ (supp (a ᵥ* Q)).card := by
  let B := Module.finBasis K U
  let Q : Matrix (Fin (finrank K U)) X K := of fun i => (B i).val
  have ind : LinearIndependent K Q := B.linearIndependent.map' U.subtype U.ker_subtype
  have in_U (i : Fin (finrank K U)) : Q i ∈ U := (B i).property
  refine ⟨Q,?_,?_⟩
  · intro x hx
    ext i
    change Q i ⬝ᵥ x = 0
    rw [dotProduct_comm]
    exact ort _ (in_U i) hx
  intro a ne
  rw [vecMul_eq_sum]
  apply mind _ (sum_mem fun i _ => U.smul_mem _ (in_U i))
  exact fun eq => ne (funext (Fintype.linearIndependent_iff.mp ind a eq))

theorem estimates (p : Nat.Primes) (V : Submodule (PF p) (X → PF p))
    (sub : rows (PF p) A P ≤ V) (short : FewShort A P m L)
    (room : finrank (PF p) V + L + l ≤ Fintype.card X) (pos : 0 < m) :
    let a := pr (fun w : X → Bool => vec (PF p) (bitrow w) ∈ V)
    a ≤ 1/(p.val:ℝ)^l + exp (-2*(m:ℝ)/(p.val:ℝ)^2) ∧
    a ≤ 1/(p.val:ℝ) + 4/√(m:ℝ) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨U,d,ort,mind⟩ := many_normals V sub (short p) room
  obtain ⟨Q,hQ,kQ⟩ := equations V U ort mind
  constructor
  · have b : pr (fun w : X → Bool => Q *ᵥ vec (PF p) (bitrow w) = 0) ≤
        1/(p.val:ℝ)^Fintype.card (Fin (finrank (PF p) U)) + exp (-2*(m:ℝ)/(p.val:ℝ)^2) :=
      ten (p:=p.val) (m:=(m:ℝ)) Q (fun a ha => by exact_mod_cast kQ a ha)
    rw [Fintype.card_fin] at b
    apply (pr_mono (fun _ hw => hQ _ hw)).trans (b.trans _)
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by have := p.property.pos; positivity)
      (pow_le_pow_right₀ (by exact_mod_cast p.property.pos) d.le)
  let i : Fin (finrank (PF p) U) := ⟨l,d⟩
  have hz : (Pi.single i 1 : Fin (finrank (PF p) U) → PF p) ≠ 0 := by
    intro g
    have t := congrFun g i
    simp at t
  let v := (Pi.single i 1 : Fin (finrank (PF p) U) → PF p) ᵥ* Q
  have ge : m ≤ (supp v).card := kQ _ hz
  have h (x : X → PF p) (hx : x ∈ V) : v ⬝ᵥ x = 0 := by
    unfold v
    rw [←dotProduct_mulVec,hQ _ hx,dotProduct_zero]
  have z := eleven (p:=p.val) v (pos.trans_le ge)
  apply (pr_mono (fun _ hw => h _ hw)).trans ((z.1.trans z.2).trans _)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (sqrt_le_sqrt (by exact_mod_cast ge)))

end
end BD.Fair
