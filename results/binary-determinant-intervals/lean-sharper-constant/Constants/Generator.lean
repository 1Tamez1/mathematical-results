import Constants.OffsetFrame

/-! Lift a single simultaneous generator by a direct CRT construction.
The lift has unrestricted height. Only its coset will matter. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def Avoids (A : Matrix X X ℤ) (y : X → ℤ) :=
  ∀ p ∈ divisors A.det, vec (PF p) y ∉ rspace (PF p) Aᵀ

lemma axis_lift (V : ∀ p : Nat.Primes, Submodule (PF p) (X → PF p))
    (S : Finset Nat.Primes) (h : ∀ p ∈ S, finrank (PF p) (V p) < Fintype.card X) :
    ∃ y : X → ℤ, ∀ p ∈ S, vec (PF p) y ∉ V p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨y,hy⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    by_cases ok : vec (PF p) y ∈ V p
    case neg =>
      refine ⟨y,fun q hq => ?_⟩
      rcases mem_insert.mp hq with rfl|u
      · exact ok
      exact hy q u
    obtain ⟨i,outside⟩ := outside_exists _ (h p (mem_insert_self _ _))
    let P : ℕ := ∏ q ∈ S, q.val
    have old (q : Nat.Primes) (hq : q ∈ S) : (P:PF q) = 0 := by
      change (P:ZMod q.val)=0
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_prod_of_mem (fun q : Nat.Primes => q.val) hq
    have live : (P:PF p) ≠ 0 := by
      unfold P;rw [Nat.cast_prod,prod_ne_zero_iff]
      intro q hq eq
      have u := (ZMod.natCast_eq_zero_iff q.val p.val).mp eq
      have : p = q := Subtype.ext (((Nat.dvd_prime q.property).mp u).resolve_left p.property.ne_one)
      exact hp (this.symm ▸ hq)
    refine ⟨y + Pi.single i (P:ℤ),fun q hq => ?_⟩
    rw [vec_add,vec_single,Int.cast_natCast]
    rcases mem_insert.mp hq with rfl|u
    · intro a
      exact outside (((V q).smul_mem_iff live).mp (((V q).add_mem_iff_right ok).mp a))
    rw [old q u,zero_smul,add_zero]
    exact hy q u

theorem crt_lift (nz : A.det ≠ 0) : ∃ y, Avoids A y := by
  apply axis_lift (fun p => rspace (PF p) Aᵀ)
  intro p hp
  rw [col_width]
  have u := missing_prime p hp nz
  unfold defect at u;omega

lemma translated_mem (A : Matrix X X ℤ) (x : X → ℤ) (p : Nat.Primes) :
    vec (PF p) (translateRow A x) ∈ rspace (PF p) A := by
  have v : vec (PF p) (translateRow A x) = ∑ i, (x i:PF p) • vec (PF p) (A i) := by
    ext y
    simp [vec,translate_entry,Finset.sum_apply]
  rw [v]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (row_in _ _ _)

lemma Avoids.shift {y : X → ℤ} (h : Avoids A y) (x : X → ℤ) :
    Avoids A (y-translateRow Aᵀ x) := by
  intro p hp u
  rw [vec_sub] at u
  exact h p hp ((Submodule.sub_mem_iff_left _ (translated_mem _ _ _)).mp u)

lemma Avoids.full {y : X → ℤ} (h : Avoids A y) (nz : A.det ≠ 0) (df : deficiency A 1)
    (p : Nat.Primes) : rspace (PF p) Aᵀ ⊔ rspace (PF p) (col1 y)ᵀ = ⊤ := by
  let V := rspace (PF p) Aᵀ
  let W := V ⊔ rspace (PF p) (col1 y)ᵀ
  by_contra ne
  have top := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (show W ≠ ⊤ from ne))
  rw [finrank_top,finrank_pi] at top
  have sm : finrank (PF p) V ≤ finrank (PF p) W := finrank_mono le_sup_left
  have eq : finrank (PF p) V = (over (PF p) A).rank := col_width _ _
  have low := df p
  unfold defect at low
  have dv : p ∈ divisors A.det :=
    (mem_divisors nz).mpr (defect_positive.mp (by unfold defect;omega))
  have sub : W ≤ V := (Submodule.eq_of_le_of_finrank_le
    (show V ≤ W from le_sup_left) (by omega)).symm.le
  have col : rspace (PF p) (col1 y)ᵀ ≤ V := le_sup_right.trans sub
  exact h p dv (col (row_in (PF p) (col1 y)ᵀ ()))

end
end BD.Optim
