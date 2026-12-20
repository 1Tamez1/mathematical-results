import Proof.Completion
import Presentation.DyadicDet

/-! Primitive rectangular integer matrices in arbitrary codimension.
A completion uses the prescribed row positions. Positive codimension
allows the last row to set the orientation. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def FullMod (A : Matrix X Y ℤ) := ∀ p : Nat.Primes, (over (PF p) A).rank = Fintype.card X

def minorsGcd (A : Matrix X Y ℤ) :=
  univ.gcd fun e : X ↪ Y => (A.submatrix id e).det.natAbs

lemma pivot_minor (K : Type) [Field K] (A : Matrix X Y ℤ) :
    (over K A).rank = Fintype.card X ↔
      ∃ e : X ↪ Y, ((A.submatrix id e).det : K) ≠ 0 := by
  have eq : (over K A).rank = finrank K (rows K Aᵀ univ) := by
    rw [← rank_over,← rank_transpose (over K A)]
    rfl
  rw [eq]
  constructor
  · intro h
    obtain ⟨s,_,hs,hc⟩ := pivots (⊥ : Submodule K (X → K)) Aᵀ univ
    rw [finrank_bot,zero_add,bot_sup_eq,h] at hc
    rw [bot_sup_eq,bot_sup_eq] at hs
    let f : X ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hc])
    let e : X ↪ Y := ⟨fun i => (f i).val, fun _ _ he => f.injective (Subtype.ext he)⟩
    refine ⟨e,?_⟩
    rw [← det_transpose,integer_det_test]
    have q : rows K (A.submatrix id e)ᵀ univ = rows K Aᵀ s := by
      apply le_antisymm <;> apply rows_le.mpr
      · intro i _
        exact mem_rows (A:=Aᵀ) (f i).property
      intro j hj
      obtain ⟨i,hi⟩ := f.surjective ⟨j,hj⟩
      have he : e i = j := congrArg Subtype.val hi
      rw [←he]
      exact mem_rows (A:=(A.submatrix id e)ᵀ) (mem_univ i)
    rwa [q,hs]
  rintro ⟨e,h⟩
  rw [← det_transpose,integer_det_test] at h
  have le : rows K (A.submatrix id e)ᵀ univ ≤ rows K Aᵀ univ :=
    rows_le.mpr fun i _ => mem_rows (A:=Aᵀ) (mem_univ (e i))
  have hi := Submodule.finrank_le (rows K Aᵀ univ)
  rw [finrank_pi] at hi
  exact le_antisymm hi (h.ge.trans (finrank_mono le))

theorem fullMod_iff_minorsGcd (A : Matrix X Y ℤ) : FullMod A ↔ minorsGcd A = 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd hn
    let p : Nat.Primes := ⟨q,hq⟩
    obtain ⟨e,he⟩ := (pivot_minor (PF p) A).mp (h p)
    have dvd : q ∣ (A.submatrix id e).det.natAbs :=
      dv.trans (gcd_dvd (s:=univ) (f:=fun i : X ↪ Y => (A.submatrix id i).det.natAbs)
        (mem_univ e))
    exact he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.natCast_dvd.mpr dvd))
  intro h p
  apply (pivot_minor (PF p) A).mpr
  by_contra! no
  have dvd : p.val ∣ minorsGcd A := by
    apply Finset.dvd_gcd
    intro e _
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p.val).mp (no e))
  rw [h] at dvd
  exact p.property.not_dvd_one dvd

lemma height_free (A : Matrix Y Y ℤ) :
    ∃ k : ℕ, (∀ i j, |A i j| ≤ (2:ℤ)^k) ∧ 65536 ≤ 2^k ∧
      64 * ((Fintype.card Y + k)*Fintype.card Y) ≤ 2^k := by
  let d := univ.sup fun i => univ.sup fun j => (A i j).natAbs
  let k := d + 128*Fintype.card Y + 16
  have large : 16 ≤ k := by unfold k; omega
  have many : 128*Fintype.card Y ≤ k := by unfold k; omega
  refine ⟨k,?_,(show 65536 ≤ 2^16 by decide).trans (Nat.pow_le_pow_right (by decide) large),?_⟩
  · intro i j
    have le : (A i j).natAbs ≤ d :=
      (le_sup (f:=fun v => (A i v).natAbs) (mem_univ j)).trans
        (le_sup (f:=fun u => univ.sup fun v => (A u v).natAbs) (mem_univ i))
    have small : (A i j).natAbs ≤ k := le.trans (by unfold k; omega)
    rw [← Int.natCast_natAbs]
    exact_mod_cast small.trans (Nat.lt_two_pow_self (n:=k)).le
  have a : Fintype.card Y + k ≤ 2*k := by omega
  have l := Nat.mul_le_mul_right (Fintype.card Y) a
  have r := Nat.mul_le_mul_left k many
  have d2 := overhead k (by omega)
  nlinarith only [l,r,d2,Nat.zero_le k]

lemma saved_rows (K : Type) [Field K] (A : Matrix X Y ℤ) (B : Matrix Y Y ℤ)
    (s : Finset Y) (f : X ≃ s) (h : ∀ i, B (f i) = A i) :
    rows K B s = rows K A univ := by
  apply le_antisymm <;> apply rows_le.mpr
  · intro j hj
    obtain ⟨i,e⟩ := f.surjective ⟨j,hj⟩
    have q : (f i).val = j := congrArg Subtype.val e
    rw [←q,h]; exact mem_rows (mem_univ i)
  intro i _
  rw [←h]; exact mem_rows (f i).property

lemma complete_somewhere (A : Matrix X Y ℤ) (h : FullMod A)
    (lt : Fintype.card X < Fintype.card Y) :
    ∃ (e : X ↪ Y) (B : Matrix Y Y ℤ), B.det = 1 ∧ ∀ i, B (e i) = A i := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let K := PF p
  have full : finrank K (rows K A univ) = Fintype.card X :=
    (rank_over K A).symm.trans (h p)
  obtain ⟨t,_,te,tc⟩ := pivots (rows K A univ) pick univ
  have top : rows K (pick (X:=Y)) univ = ⊤ := axes_all
  rw [top,sup_top_eq] at te
  rw [top,sup_top_eq,finrank_top,finrank_pi,full] at tc
  have sz : (tᶜ : Finset Y).card = Fintype.card X := by rw [card_compl]; omega
  let f : X ≃ (tᶜ : Finset Y) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,sz])
  let e : X ↪ Y := ⟨fun i => (f i).val, fun _ _ he => f.injective (Subtype.ext he)⟩
  let B : Matrix Y Y ℤ := of fun j => if hj : j ∈ tᶜ then A (f.symm ⟨j,hj⟩) else pick j
  have prev (i : X) : B (f i) = A i := by
    change (if hj : (f i).val ∈ tᶜ then A (f.symm ⟨(f i).val,hj⟩) else pick _) = _
    rw [dif_pos (f i).property]
    simp
  have extra (j : Y) (hj : j ∈ t) : B j = pick j := by
    exact dif_neg (by simpa using hj : j ∉ tᶜ)
  have nz : B.det ≠ 0 := by
    have good : (B.det : K) ≠ 0 := by
      have u : tᶜ ∪ t = univ := by rw [union_comm,union_compl]
      have side : rows K B t = rows K pick t := rows_congr extra
      rw [integer_det_test,←u,rows_union,saved_rows K A B tᶜ f prev,side,te,finrank_top,finrank_pi]
    intro z; exact good (by rw [z,Int.cast_zero])
  have prim : PrimRows B tᶜ := by
    intro q
    rw [saved_rows (PF q) A B tᶜ f prev,← rank_over,h q,sz]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨k,bd,ht,big⟩ := height_free B
  obtain ⟨D,pr,_,_,_,keep⟩ := fill prim nz bd rfl ht big (t.erase j)
    (notMem_erase _ _) (by simpa using hj) (extra j hj)
    (fun i hi => extra i (mem_of_mem_erase hi)) (fun _ hi => by simpa using mem_of_mem_erase hi)
  have u : tᶜ ∪ t.erase j = univ.erase j := by
    ext x
    by_cases q : x = j
    · simp [q,hj]
    by_cases r : x ∈ t <;> simp [q,r]
  rw [u] at pr
  obtain ⟨x,hx⟩ := primitive_iff_completion.mp pr
  refine ⟨e,D.updateRow j x,hx,fun i => ?_⟩
  have excl : e i ∉ t := mem_compl.mp (f i).property
  have ne : e i ≠ j := by rintro eq; exact excl (eq.symm ▸ hj)
  rw [updateRow_ne ne,keep _ (fun g => excl (mem_of_mem_erase g))]
  exact prev i

lemma transport_completion {A : Matrix X Y ℤ} {B : Matrix Y Y ℤ}
    (lt : Fintype.card X < Fintype.card Y) (e f : X ↪ Y)
    (det : B.det = 1) (save : ∀ i, B (f i) = A i) :
    ∃ C : Matrix Y Y ℤ, C.det = 1 ∧ ∀ i, C (e i) = A i := by
  let g := e.toEquivRange.symm.trans f.toEquivRange
  let σ : Equiv.Perm Y := g.extendSubtype
  have move (i : X) : σ (e i) = f i := by
    rw [show σ = g.extendSubtype from rfl, Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self i)]
    change (g (e.toEquivRange i)).val = _
    unfold g
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  let D := B.submatrix σ id
  have unit : D.det * D.det = 1 := by
    unfold D
    rw [det_permute,det,mul_one,Int.cast_id,← Units.val_mul,Int.units_mul_self,Units.val_one]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.map e)ᶜ.card by
    rw [card_compl,card_map,card_univ]; omega)
  refine ⟨D.updateRow j (D.det • D j),?_,fun i => ?_⟩
  · rw [det_updateRow_smul,updateRow_eq_self,unit]
  have ne : e i ≠ j := fun u => (mem_compl.mp hj) (mem_map.mpr ⟨i,mem_univ i,u⟩)
  rw [updateRow_ne ne]
  change B (σ (e i)) = _
  rw [move,save]

lemma fullMod_of_completion {A : Matrix X Y ℤ} {B : Matrix Y Y ℤ}
    (e : X ↪ Y) (d : B.det = 1) (h : ∀ i, B (e i) = A i) : FullMod A := by
  intro p
  let K := PF p
  let s := univ.map e
  have eq : rows K B s = rows K A univ := by
    apply le_antisymm <;> apply rows_le.mpr
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      rw [h]; exact mem_rows (mem_univ i)
    intro i _
    rw [←h]
    exact mem_rows (mem_map.mpr ⟨i,mem_univ i,rfl⟩)
  have size : s.card = Fintype.card X := by simp [s]
  have all := (integer_det_test K B).mp (by rw [d]; simp)
  have bound := rank_sup_le (rows K B s) (rows K B sᶜ)
  rw [← rows_union,union_compl,all,eq] at bound
  have lo := rows_rank_le (K:=K) B sᶜ
  have hi := rows_rank_le (K:=K) A univ
  rw [card_univ] at hi
  have total := card_add_card_compl s
  change (over K A).rank = _
  rw [rank_over]
  omega

/-- All full-size minors are allowed. The prescribed rows stay in their
prescribed order, including for the empty family. -/
theorem fullMod_iff_completion (A : Matrix X Y ℤ)
    (lt : Fintype.card X < Fintype.card Y) (e : X ↪ Y) :
    FullMod A ↔ ∃ B : Matrix Y Y ℤ, B.det = 1 ∧ ∀ i, B (e i) = A i := by
  constructor
  · intro h
    obtain ⟨f,B,d,g⟩ := complete_somewhere A h lt
    exact transport_completion lt e f d g
  rintro ⟨B,d,h⟩
  exact fullMod_of_completion e d h

/-- With no free row, primitivity fixes only the absolute value. -/
theorem fullMod_square (A : Matrix X X ℤ) : FullMod A ↔ |A.det| = 1 := by
  constructor
  · intro h
    have q : A.det.natAbs = 1 := by
      by_contra hn
      obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd hn
      have vis := (det_iff_rank _).mpr (h ⟨p,hp⟩)
      rw [det_over] at vis
      exact vis ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr dv))
    rw [←Int.natCast_natAbs,q,Nat.cast_one]
  intro d p
  rw [← det_iff_rank,det_over]
  rcases eq_or_eq_neg_of_abs_eq (show |A.det| = |(1:ℤ)| by simpa using d) with e|e <;>
    rw [e] <;> simp

end
end BD
