import Presentation.BoxRound

/-! Only one original edge can cross a specified output cut.
The two vertex counts follow from the maximum distance rounded down. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

variable {p q : Fin (n+1) → Fin (n+1)}

variable {m r s : ℕ} {R : ℕ → ℕ}

lemma node_count {T : Finset (PathCell n)} {a : ℕ}
    (h : ∀ z ∈ T, ∃ x, z = node x ∧ a ≤ x.val ∧ x.val < a+r) :
    T.card ≤ r := by
  let f : PathCell n → ℕ := Sum.elim (fun x => x.val-a) (fun _ => 0)
  rw [← card_range r]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨x,rfl,b,c⟩ := h _ hz
    exact mem_range.mpr (show x.val-a < r by omega)
  intro z hz v hv d
  obtain ⟨x,rfl,b,c⟩ := h _ hz
  obtain ⟨y,rfl,e,g⟩ := h _ hv
  change x.val-a=y.val-a at d
  exact congrArg node (Fin.ext (by omega))

lemma at_vertex {u : ℕ} (a : 0 < r) (y : Fin (n+1)) :
    (active (route (dropTo r u)) (node y)).card ≤ r := by
  apply node_count (a:=y.val)
  rintro (x|i) h
  · have e : dropTo r u x = y := by
      by_contra v
      simp [active_mem,route,node,atom,v] at h
    exact ⟨x,rfl,e ▸ Fin.le_iff_val_le_val.mp (dropTo_le r u x),e ▸ dropTo_low a u x⟩
  simp [active_mem,route,node] at h

lemma span_le {j : Fin n} {x y : Fin (n+1)} (a : x ≤ y) (t : spanBit j x y ≠ 0) :
    x.val ≤ j.val ∧ j.val < y.val := by
  have b := Fin.le_iff_val_le_val.mp a
  unfold spanBit stepBit at t
  split_ifs at t <;> first | omega | simp [cancel] at t

lemma along_edge (v : Monotone p) (j : Fin n) :
    (active (route p) (link j)).card ≤ 1 := by
  rw [card_le_one]
  rintro (a|a) e (b|b) f <;> simp [active_mem,link,route] at *
  have g (i : Fin n) : p i.castSucc ≤ p i.succ :=
    v (by simp [Fin.le_iff_val_le_val])
  have t := span_le (g a) e
  have u := span_le (g b) f
  have ne (i j : Fin n) (d : i < j) : (p i.succ).val ≤ (p j.castSucc).val :=
    Fin.le_iff_val_le_val.mp (v (by simpa [Fin.le_iff_val_le_val] using d))
  rcases lt_trichotomy a b with h|h|h
  · have := ne a b h
    omega
  · exact h
  have := ne b a h
  omega

lemma sweep_edge {u : ℕ} (a : 0 < r) (b : 0 < s) (c : s ≤ r) (j : Fin n) :
    (active (arc (dropTo s u) (dropTo r u)) (link j)).card ≤ r := by
  apply node_count (a:=j.val)
  rintro (x|i) h
  · rw [active_mem] at h
    change spanBit j (dropTo s u x) (dropTo r u x) ≠ 0 at h
    have := Fin.le_iff_val_le_val.mp (dropTo_le s u x)
    have := Fin.le_iff_val_le_val.mp (dropTo_le r u x)
    have := dropTo_low a u x
    have := dropTo_low b u x
    refine ⟨x,rfl,?_⟩
    unfold spanBit stepBit at h
    split_ifs at h <;> first | omega | simp [cancel] at h
  simp [active_mem,arc,link] at h

def drops (n : ℕ) (R : ℕ → ℕ) (u : ℕ) (i : ℕ) := dropTo (n:=n) (R i) u

lemma line_rows (n : ℕ) (t : Monotone R) (pr : ∀ i, 0 < R i) (u : ℕ) :
    Rows (line n) (along (drops n R u)) (travel (drops n R u)) R 1 := by
  refine ⟨line_steps _,line_depth n,?_,?_⟩
  · rintro i (y|j)
    · simpa only [line,Sum.elim_inl,Nat.sub_zero,pow_one] using at_vertex (u:=u) (pr i) y
    simpa [line,along,drops] using along_edge (sorted n (u:=u) (pr i)) j
  rintro i (y|j)
  · have e : travel (drops n R u) i (node y) = ∅ := by
      ext z
      rcases z with (z|z) <;> simp [travel,active_mem,node,arc]
    rw [e,card_empty]
    exact Nat.zero_le _
  simpa [line,travel,drops] using sweep_edge (u:=u) (pr i) (pr (i-1)) (t (Nat.sub_le _ _)) j

end
end Presentation.Mesh
