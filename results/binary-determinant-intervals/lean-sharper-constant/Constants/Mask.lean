import Constants.Advances

/-! Inclusion coefficients on a nonempty down-set of masks. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}

structure Pack (S : Fin n → Finset ℕ) : Prop where
  pos : ∀ i, S i ≠ ∅
  early : ∀ i j, S i ⊆ S j → i ≤ j
  full : ∀ i U, U ≠ ∅ → U ⊆ S i → ∃ j, S j = U

def sub (S : Fin n → Finset ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of (fun i j => if S i ⊆ S j then 1 else 0)

lemma Pack.inj (h : Pack S) : Function.Injective S :=
  fun i j e => le_antisymm (h.early i j e.le) (h.early j i e.ge)

lemma Pack.det (h : Pack S) : (sub S).det=1 := by
  have up : (sub S).BlockTriangular id := by
    intro i j hi
    change j < i at hi
    exact if_neg (fun u => hi.not_ge (h.early i j u))
  rw [det_of_upperTriangular up]
  exact prod_eq_one fun i _ => if_pos (Subset.refl _)

lemma Pack.evaluate (h : Pack S) (f : Finset ℕ → ℤ) (j : Fin n) :
    ((f ∘ S) ᵥ* sub S) j + f ∅ = ∑ U ∈ (S j).powerset, f U := by
  let L := univ.filter (fun i => S i ⊆ S j)
  have e : L.image S = ((S j).powerset).erase ∅ := by
    ext U
    simp only [L,mem_image,mem_filter,mem_univ,true_and,mem_erase,mem_powerset]
    constructor
    · rintro ⟨i,u,rfl⟩;exact ⟨h.pos _,u⟩
    rintro ⟨pos,le⟩
    obtain ⟨i,rfl⟩ := h.full j U pos le
    exact ⟨i,le,rfl⟩
  have z : ∅ ∈ (S j).powerset := mem_powerset.mpr (empty_subset _)
  rw [←sum_erase_add _ _ z,←e,sum_image h.inj.injOn]
  simp [L,sum_filter,vecMul,dotProduct,sub]

def freq (P : Finset ℕ) : ℤ := (-1)^P.card
def rate (P : Finset ℕ) : ℤ := 2^(P.card-1)

lemma freq_abs (P : Finset ℕ) : |freq P| = 1 := by simp [freq,abs_pow]

lemma rate_pos (P : Finset ℕ) : 1 ≤ rate P := one_le_pow₀ (by decide)

lemma weight (u : U ≠ ∅) : 2 * (-(freq U)*rate U) = -(-2:ℤ)^U.card := by
  have l := card_pos.mpr (nonempty_iff_ne_empty.mpr u)
  unfold freq rate
  have e : (2:ℤ)^U.card=2^(U.card-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel l]
  rw [show (-2:ℤ)=(-1)*2 by decide,mul_pow,e];ring

def parity (P U : Finset ℕ) : ℤ := if U ⊆ P then -freq U * rate U else 0
def adjust (P W U : Finset ℕ) : ℤ := if U ⊆ P ∧ W ⊆ U then -freq U else 0

lemma total_freq (P : Finset ℕ) : ∑ U ∈ P.powerset, (-2:ℤ)^U.card = freq P := by
  have v := prod_add (fun _ : ℕ => (-2:ℤ)) (fun _ => (1:ℤ)) P
  simp [freq] at v ⊢
  exact v.symm

lemma cancel (P W : Finset ℕ) :
    (∑ U ∈ P.powerset, if W ⊆ U then freq U else 0) = if P=W then freq W else 0 := by
  by_cases eq : P=W
  · subst P
    rw [if_pos rfl,sum_eq_single W]
    · simp
    · intro U hu ne
      exact if_neg (fun h => ne (Subset.antisymm (mem_powerset.mp hu) h))
    simp
  rw [if_neg eq]
  by_cases sub : W ⊆ P
  · obtain ⟨i,hi,wi⟩ := not_subset.mp (show ¬P ⊆ W from fun u => eq (Subset.antisymm u sub))
    rw [←insert_erase hi,sum_powerset_insert (notMem_erase i P),←sum_add_distrib]
    apply sum_eq_zero
    intro U hu
    have ne : i ∉ U := fun t => notMem_erase i P (mem_powerset.mp hu t)
    have m : W ⊆ insert i U ↔ W ⊆ U :=
      ⟨fun h j hj => (mem_insert.mp (h hj)).resolve_left (by rintro rfl;contradiction),
       fun h => h.trans (subset_insert _ _)⟩
    rw [show freq (insert i U) = -freq U by simp [freq,card_insert_of_notMem ne,pow_succ]]
    by_cases v : W ⊆ U <;> simp [m,v]
  apply sum_eq_zero
  exact fun U hu => if_neg (fun e => sub (e.trans (mem_powerset.mp hu)))


end
end BD.Optim.Cube
