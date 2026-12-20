import Constants.Signal

/-! A bounded-height version of the rank-drop detector. It also
applies after adding a nonbinary line. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X I : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]

theorem bounded_detector {k : ℕ} (K : Type) [Field K] (A : I → X → ℤ) (s : Finset I)
    (b : ∀ i ∈ s, ∀ j, |A i j| ≤ (2:ℤ)^k) :
    ∃ B : Matrix X X ℤ, (∀ i j, |B i j| ≤ (2:ℤ)^k) ∧ (B.det : K) ≠ 0 ∧
      ∀ (F : Type) [Field F], finrank F (rows F A s) < finrank K (rows K A s) →
        (B.det : F) = 0 := by
  obtain ⟨r,hr,re,rc⟩ := pivots (⊥ : Submodule K (X → K)) A s
  rw [bot_sup_eq,bot_sup_eq] at re
  rw [finrank_bot,zero_add,bot_sup_eq] at rc
  obtain ⟨t,_,te,tc⟩ := pivots (rows K A s) pick univ
  have top : rows K (pick (X:=X)) univ = ⊤ := axes_all
  rw [top,sup_top_eq] at te
  rw [top,sup_top_eq,finrank_top,finrank_pi] at tc
  let R := r.image A ∪ t.image pick
  have sp (F : Type) [Field F] : rows F id R = rows F A r ⊔ rows F pick t := by
    unfold R; rw [rows_union,rows_image,rows_image]
  have v : rows K id R = ⊤ := by rw [sp,re,te]
  have low := rows_rank_le (K:=K) id R
  rw [v,finrank_top,finrank_pi] at low
  have up : R.card ≤ r.card + t.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let e : X ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; omega)
  let B : Matrix X X ℤ := of fun i => (e i).val
  have key (F : Type) [Field F] : rows F B univ = rows F id R := by
    apply le_antisymm <;> apply rows_le.mpr
    · intro i _
      exact mem_rows (A:=id) (e i).property
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have bi : B i = x := congrArg Subtype.val hi
    change vec F x ∈ _
    rw [← bi]; exact mem_rows (mem_univ _)
  refine ⟨B,?_,?_,?_⟩
  · intro i j
    have u : B i ∈ R := (e i).property
    rcases mem_union.mp u with u | u
    · obtain ⟨l,hl,eq⟩ := mem_image.mp u
      rw [← eq]; exact b l (hr hl) j
    obtain ⟨l,_,eq⟩ := mem_image.mp u
    rw [← eq]; exact digit_bound (bit_pick _ _) _
  · rw [integer_det_test,key,v,finrank_top,finrank_pi]
  intro F _ lt
  by_contra hn
  have rr := (integer_det_test F B).mp hn
  rw [key,sp] at rr
  have line := rank_sup_le (rows F A r) (rows F pick t)
  rw [rr] at line
  have rs := finrank_mono (rows_mono (K:=F) (A:=A) hr)
  have bd := rows_rank_le (K:=F) pick t
  omega
lemma bounded_lift {k : ℕ} (T : Finset (X → ℤ))
    (b : ∀ v ∈ T, ∀ j, |v j| ≤ (2:ℤ)^k) :
    finrank K (rows K id T) ≤ finrank ℚ (rows ℚ id T) := by
  obtain ⟨B,_,h,d⟩ := bounded_detector K id T b
  by_contra! h'
  have hz : B.det = 0 := by exact_mod_cast d ℚ h'
  exact h (by rw [hz,Int.cast_zero])

def low (T : Finset (X → ℤ)) := ∀ v ∈ T, ∀ j, |v j| ≤ (2:ℤ)^Fintype.card X

theorem bounded_list (T : Finset (X → ℤ)) :
    ∃ f : slots (2*Fintype.card X) → Place,
      ∀ p : Nat.Primes, low T → finrank (PF p) (rows (PF p) id T) <
          finrank ℚ (rows ℚ id T) → some p ∈ Set.range f := by
  by_cases b : low T
  · obtain ⟨A,bA,nz,hh⟩ := bounded_detector ℚ id T b
    have count := det_count A bA
    obtain ⟨f,_,hp⟩ := list_primes (n:=2*Fintype.card X) _
      (count.trans (Nat.mul_le_mul (by omega) (by omega)))
    refine ⟨f,?_⟩
    intro p _ h
    apply hp
    have z : A.det ≠ 0 := fun t => nz (by simp [t])
    refine Nat.mem_primeFactors.mpr ⟨p.property,?_,Int.natAbs_ne_zero.mpr z⟩
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact hh (PF p) h
  exact ⟨fun _ => none,fun _ e => (b e).elim⟩

def probe (T : Finset (X → ℤ)) := (bounded_list T).choose

lemma bounded_drop (T : Finset (X → ℤ)) (y : X → ℤ)
    (b : low (insert y T)) (p : Nat.Primes)
    (rat : vec ℚ y ∉ rows ℚ id T) (modp : vec (PF p) y ∈ rows (PF p) id T) :
    some p ∈ Set.range (probe (insert y T)) := by
  apply (bounded_list _).choose_spec p b
  rw [rows_insert,rows_insert,id_eq,rank_grow rat, grow,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr modp)]
  exact Nat.lt_succ_of_le (bounded_lift (k:=Fintype.card X) T
    (fun _ hv => b _ (mem_insert_of_mem hv)))

end
end BD.Optim
