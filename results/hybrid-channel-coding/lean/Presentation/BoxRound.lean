import Presentation.BoxSegmentMove

/-! Round down with an offset, fixing zero. Once the mesh exceeds the
line length we collapse everything to zero, avoiding a tail probability. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

variable {p q : Fin (n+1) → Fin (n+1)}

variable {m r s : ℕ} {R : ℕ → ℕ}

def dropTo (r u : ℕ) (x : Fin (n+1)) : Fin (n+1) :=
  if n < r then 0 else ⟨x.val - (x.val + u) % r, by omega⟩

lemma dropTo_le (r u : ℕ) (x : Fin (n+1)) : dropTo r u x ≤ x := by
  rw [dropTo]
  split <;> simp [Fin.le_iff_val_le_val]

lemma dropTo_low (a : 0 < r) (u : ℕ) (x : Fin (n+1)) :
    x.val < (dropTo r u x).val+r := by
  rw [dropTo]
  split
  · simp
    omega
  have v := Nat.mod_lt (x.val+u) a
  show x.val < x.val-(x.val+u)%r+r
  omega

lemma dropTo_id (u : ℕ) : dropTo (n:=n) 1 u = id := by
  funext x
  rw [dropTo]
  split
  · next h =>
      have : n = 0 := by omega
      subst n
      apply Fin.ext
      simp
  apply Fin.ext
  simp [Nat.mod_one]

lemma next_mod (x r : ℕ) (p : 0 < r) (h : (x+1)%r ≠ 0) : (x+1)%r = x%r+1 := by
  have := Nat.mod_lt x p
  rw [← Nat.mod_add_mod] at h ⊢
  rcases (show x%r+1 ≤ r by omega).eq_or_lt with g|g
  · rw [g,Nat.mod_self] at h
    contradiction
  exact Nat.mod_eq_of_lt g

lemma flat {u : ℕ} {i : Fin n} (p : 0 < r) (h : (i.val+1+u)%r ≠ 0) :
    dropTo r u i.castSucc = dropTo r u i.succ := by
  unfold dropTo
  split
  · rfl
  apply Fin.ext
  simp only [Fin.coe_castSucc,Fin.val_succ]
  rw [add_right_comm i.val 1 u] at h ⊢
  rw [next_mod _ _ p h]
  omega

lemma sorted (n : ℕ) {u : ℕ} (a : 0 < r) :
    Monotone (dropTo (n:=n) r u) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  by_cases q : (i.val+1+u)%r = 0
  · unfold dropTo
    split
    · exact le_rfl
    simp [Fin.le_iff_val_le_val,q]
    omega
  exact (flat a q).le

lemma crossed {u : ℕ} {i j : Fin n} (p : 0 < r)
    (t : spanBit j (dropTo r u i.castSucc) (dropTo r u i.succ) ≠ 0) :
    r ≤ n ∧ r ∣ i.val+1+u := by
  have v : dropTo r u i.castSucc ≠ dropTo r u i.succ := by
    intro e
    simp [spanBit,e,cancel] at t
  constructor
  · by_contra! h
    simp [dropTo,h] at v
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  exact v (flat p h)

lemma residue_count (p : 0 < r) (q : r ∣ m) (t : ℕ) :
    (univ.filter (fun u : Fin m => r ∣ t+u.val)).card * r ≤ m := by
  let f (u : Fin m) := u.val/r
  have h : (univ.filter (fun u : Fin m => r ∣ t+u.val)).card ≤ (range (m/r)).card := by
    apply card_le_card_of_injOn f
    · intro u _
      rw [mem_coe,mem_range]
      exact (Nat.div_lt_iff_lt_mul p).mpr (by rw [mul_comm,Nat.mul_div_cancel' q]; exact u.isLt)
    intro a u b v w
    have e : a.val % r = b.val % r := by
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl t)
      exact (Nat.mod_eq_zero_of_dvd (mem_filter.mp u).2).trans
        (Nat.mod_eq_zero_of_dvd (mem_filter.mp v).2).symm
    apply Fin.ext
    have r₁ := Nat.mod_add_div a.val r
    have r₂ := Nat.mod_add_div b.val r
    unfold f at w
    rw [e,w] at r₁
    exact r₁.symm.trans r₂
  rw [card_range] at h
  exact (Nat.mul_le_mul_right r h).trans_eq (by rw [mul_comm,Nat.mul_div_cancel' q])

end
end Presentation.Mesh
