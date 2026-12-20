import Proof.CorePrep

/-! A deterministic integer perturbation giving a primitive border.
The argument applies to every initial square, without a rank assumption. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ} {s : Finset X} {i j : X}
  {t L k l b : ℕ}

lemma add_coprime {a b : ℤ} (h : a.natAbs.Coprime b.natAbs) (v : ℤ) :
    (a+v*b).natAbs.Coprime b.natAbs := by
  by_contra ng
  obtain ⟨p,hp,x,y⟩ := Nat.Prime.not_coprime_iff_dvd.mp ng
  have v1 : (p:ℤ) ∣ a+v*b := Int.natCast_dvd.mpr x
  have v2 : (p:ℤ) ∣ b := Int.natCast_dvd.mpr y
  have r : (p:ℤ) ∣ a := by
    simpa using dvd_sub v1 (dvd_mul_of_dvd_right v2 v)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp r,y⟩ h

lemma diagonal (hi : i ∉ s) (room : Room A (insert i s) t L) (sp : |A i i| + L ≤ t)
    (nz : (stage A s).det ≠ 0)
    (cop : (stage A (insert i s)).det.natAbs.Coprime (stage A s).det.natAbs)
    (pos : 1 ≤ L) :
    ∃ B, Room B (insert i s) t L ∧ |A.det| ≤ |B.det| ∧ Leading B (insert i s) := by
  suffices h : ∃ v : ℤ, |v| ≤ L ∧ |A.det| ≤ |(shift A i i v).det| ∧
        (stage A (insert i s)).det + v * (stage A s).det ≠ 0 by
    obtain ⟨v,hv,b,nonzero⟩ := h
    have mem := mem_insert_self i s
    refine ⟨shift A i i v,room.move mem mem sp hv,b,?_⟩
    have e : (stage (shift A i i v) (insert i s)).det =
        (stage A (insert i s)).det + v * (stage A s).det := by
      rw [shift_in mem,shift_det,cof,retire,erase_insert hi]
    refine ⟨by rwa [e],Or.inr ⟨i,mem,?_⟩⟩
    rw [e,erase_insert hi,shift_out hi]
    exact (add_coprime cop v).symm
  by_cases z : (stage A (insert i s)).det = 0
  · obtain ⟨e,he,u⟩ := direction A.det (cof A i i)
    refine ⟨e,?_,?_,?_⟩
    · rw [←Int.natCast_natAbs,he]; exact_mod_cast pos
    · rw [shift_det]
      simpa using u 1
    rw [z,zero_add]
    exact mul_ne_zero (by omega) nz
  exact ⟨0,by simp,by simp [shift_det],by simpa using z⟩

theorem leading_coprime (A : Matrix X X ℤ) (init : ∀ i j, |A i j| + L ≤ t)
    (cap : t ≤ 2^k) (dim : Fintype.card X ≤ 2^b) (hl : 2 ≤ l)
    (card : (b+k)*Fintype.card X+1 ≤ 2^l)
    (long : 2^Sieve.searchBits l ≤ L) (s : Finset X) :
    ∃ B, Room B s t L ∧ |A.det| ≤ |B.det| ∧ Leading B s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A,⟨fun i j => by have := init i j; omega,fun i j _ => init i j⟩,
      le_rfl,?_,Or.inl rfl⟩
    rw [stage_empty,det_one]; norm_num
  | @insert i s hi ih =>
    obtain ⟨B,h,v,g⟩ := ih
    obtain ⟨C,c,sp,w,e,co⟩ :=
      prep h g hi hl ((Nat.add_le_add_right (h.primes cap dim) 1).trans card) long
    have nz : (stage C s).det ≠ 0 := e.trans_ne g.1
    obtain ⟨D,d,u,a⟩ := diagonal hi c sp nz co
      ((by positivity : 0 < (2:ℕ)^Sieve.searchBits l).trans_le long)
    exact ⟨D,d,v.trans (w.trans u),a⟩

theorem adjusted [Nonempty X] (A : Matrix X X ℤ) (init : ∀ i j, |A i j| + L ≤ t)
    (cap : t ≤ 2^k) (dim : Fintype.card X ≤ 2^b) (hl : 2 ≤ l)
    (card : (b+k)*Fintype.card X+1 ≤ 2^l)
    (long : 2^Sieve.searchBits l ≤ L) :
    ∃ (B : Matrix X X ℤ) (j : X), (∀ i a, |B i a| ≤ t) ∧ |A.det| ≤ |B.det| ∧
      B.det ≠ 0 ∧ (cof B j j).natAbs.Coprime B.det.natAbs := by
  obtain ⟨B,room,v,z,aux⟩ := leading_coprime A init cap dim hl card long univ
  rw [stage_univ] at z aux
  rcases aux with e|⟨j,_,co⟩
  · exact (univ_nonempty.ne_empty e).elim
  rw [←retire,stage_univ] at co
  exact ⟨B,j,room.bound,v,z,co⟩

end
end BD.Core
