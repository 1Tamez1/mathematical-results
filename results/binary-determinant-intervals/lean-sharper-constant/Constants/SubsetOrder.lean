import Constants.Assignments

/-! A down-set listed by single insertions and exchanges gives
a binary determinant-one interval at order n+k+2. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}

def points (a : ℕ) : Finset ℕ := (range a).filter (a.testBit ·)

@[simp] lemma mem_points {a j : ℕ} : j ∈ points a ↔ a.testBit j = true := by
  simp only [points,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.ge_two_pow_of_testBit h),h⟩⟩

lemma points_zero : points 0 = ∅ := by ext; simp

lemma points_le {a b : ℕ} (h : points a ⊆ points b) : a ≤ b :=
  Nat.le_of_testBit fun _ t => mem_points.mp (h (mem_points.mpr t))

lemma points_inj : Function.Injective points :=
  fun _ _ e => le_antisymm (points_le e.le) (points_le e.ge)

lemma points_of (W : Finset ℕ) : ∃ t, points t = W := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,points_zero⟩
  | @insert i W _ ih =>
    obtain ⟨t,rfl⟩ := ih
    refine ⟨2^i ||| t,?_⟩
    ext j;simp only [mem_points,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,mem_insert];rw [eq_comm (a:=i)]

variable {f : ℕ → ℕ} {m k D : ℕ}

def labels (f : ℕ → ℕ) (n : ℕ) (i : Fin n) : Finset ℕ := points (f (i.val+1))

structure Prefix (f : ℕ → ℕ) (n H m : ℕ) : Prop where
  start : f 0 = 0
  small : ∀ i, i ≤ m → f i ≤ n
  apart : ∀ i j, i < j → j ≤ m → f i ≠ f j
  near : ∀ i, i < m → Near (points (f i)) (points (f (i+1)))
  bound : ∀ i, i < m → rate (points (f (i+1))) ≤ 2*(H:ℤ)

lemma Prefix.once (h : Prefix f n H m) {i j : ℕ} (x : i ≤ m) (y : j ≤ m)
    (e : points (f i) = points (f j)) : i=j := by
  rcases lt_trichotomy i j with u|u|u
  · exact (h.apart i j u y (points_inj e)).elim
  · exact u
  exact (h.apart j i u x (points_inj e.symm)).elim

lemma Prefix.sizes (h : Prefix f n H m) {i j : ℕ} (x : i ≤ j) (y : j ≤ m) :
    (points (f i)).card ≤ (points (f j)).card := by
  induction j, x using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have u := h.near j y
    have e := card_sdiff_add_card_inter (points (f j)) (points (f (j+1)))
    have t := card_sdiff_add_card_inter (points (f (j+1))) (points (f j))
    rw [inter_comm, u.new] at t
    exact (ih (by omega)).trans (by have := u.old;omega)

lemma Prefix.sequence (h : Prefix f n H m) {i j : ℕ} (x : i ≤ m) (y : j ≤ m)
    (sub : points (f i) ⊆ points (f j)) : i ≤ j := by
  by_contra! no
  have t := eq_of_subset_of_card_le sub (h.sizes no.le x)
  exact no.ne (h.once y x t.symm)

lemma Prefix.frame (h : Prefix f n H n) : Pack (labels f n) := by
  have e : points (f 0) = ∅ := by rw [h.start,points_zero]
  let g : Fin (n+1) → Fin (n+1) := fun i => ⟨f i, Nat.lt_succ_of_le (h.small i (by omega))⟩
  have inj : Function.Injective g := by
    intro i j t
    exact Fin.ext (h.once (by omega) (by omega) (congrArg points (congrArg Fin.val t)))
  have hit := Finite.surjective_of_injective inj
  constructor
  · intro i z
    have := h.once (i:=0) (j:=i.val+1) (by omega) (by omega) (e.trans z.symm)
    omega
  · intro i j sub
    exact Nat.le_of_succ_le_succ (h.sequence (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) sub)
  intro i U hu sub
  obtain ⟨a,rfl⟩ := points_of U
  have t : a ≤ n := (points_le sub).trans (h.small _ (by omega))
  obtain ⟨j,hj⟩ := hit ⟨a,by omega⟩
  have eq : f j.val = a := congrArg Fin.val hj
  have pos : 0 < j.val := by
    by_contra! z
    rw [←eq,show j.val = 0 by omega,e] at hu;contradiction
  exact ⟨⟨j.val-1,by omega⟩,by simp [labels,Nat.sub_add_cancel pos,eq]⟩

def score (f : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => let q := rate (points (f (i+1)))
           q+(q-1)*score f i

theorem subset_interval (pn : 0 < n) (h : Prefix f n H n) (code : Codec H k)
    (high : (D:ℤ) ≤ H*(1+score f n)) :
    Realized (n+k+2) D := by
  letI : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  let S := labels f n
  have pack : Pack S := h.frame
  have cost (i : Fin n) : rate (S i) ≤ 2*(H:ℤ) := h.bound i i.isLt
  apply realize (E:=sub S) (P:=fun i => observe S (points (f i))) (q:=fun i => rate (S i))
    (V:=score f) code rfl (fun _ => rfl) (fun i => rate_pos _) _ pack.det (pack.par_bits _)
    (fun j => (fee _ _).trans (cost j)) high
  intro i
  apply pack.play (P:=points (f i.val)) (i:=i) (h.near _ i.isLt) _ cost
  intro j sub
  exact h.sequence (i:=j.val+1) (j:=i.val) (by omega) (by omega) sub


end
end BD.Optim.Cube
