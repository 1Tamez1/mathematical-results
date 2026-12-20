import Channel.EncoderBoxes

/-! Localizing a box cochain with the exact binomial coefficient for
the number of orientations. The recursion is Pascal's rule, with an
inactive last axis costing one transverse width. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {ι : Type} {n r h : ℕ} {S : Finset ι}
    {d : ι → ℕ} {v : ι → Point n r} {f : Box n r → Bit}

def facesCost (n r h d : ℕ) := (r.choose h:ℝ) * width n d ^ (r-h)

lemma faces_nonneg (n r h d : ℕ) : 0 ≤ facesCost n r h d :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (width_pos _ _).le _)

lemma pascal_cost (n r h d : ℕ) :
    facesCost n r (h+1) d * width n d + facesCost n r h d =
      facesCost n (r+1) (h+1) d := by
  simp only [facesCost,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
  rcases lt_or_ge h r with v|v
  · rw [show r-h=r-(h+1)+1 by omega,pow_succ]
    ring
  simp [Nat.choose_eq_zero_of_lt (show r < h+1 by omega)]

theorem orientation_bound (t : Located S d v f h) :
    boxNorm n r h f ≤ ∑ i ∈ S, facesCost n r h (d i) := by
  induction r generalizing h S with
  | zero =>
    cases h with
    | zero =>
      rw [boxNorm]
      split
      · exact sum_nonneg fun _ _ => faces_nonneg _ _ _ _
      next u =>
        obtain ⟨i,g,_⟩ := t () rfl u
        exact (show 1 ≤ facesCost n 0 0 (d i) by simp [facesCost]).trans
          (single_le_sum (f:=fun i => facesCost n 0 0 (d i)) (fun _ _ => faces_nonneg _ _ _ _) g)
    | succ h => exact sum_nonneg fun _ _ => faces_nonneg _ _ _ _
  | succ r ih =>
    have a := (mean_mono (fun w => ih (locate_node t w))).trans
      (mean_centers S d (fun i => (v i).2) (fun i => facesCost n r h (d i))
        (fun _ => faces_nonneg _ _ _ _))
    cases h with
    | zero =>
      rw [boxNorm]
      simpa [facesCost,pow_succ] using a
    | succ h =>
      have u := mean_mono fun w => mean_mono fun y => ih (locate_path t y w)
      rw [mean_const,mean_const] at u
      rw [boxNorm]
      refine (add_le_add a u).trans_eq ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => pascal_cost _ _ _ _

variable {k m D M : ℕ} (A : Encoder n r m k D M)

def orientFee (n r D M : ℕ) (i : ℕ) := (M:ℝ) * facesCost n r i D

def localFee (z : Box m k) := (A.related z).card * facesCost n r ((grid m k).dim z) 0

def degreeFee (n r k B : ℕ) (i : ℕ) := (↑(B*mult k:ℕ):ℝ) * facesCost n r i 0

theorem orientation_boxes : Bounds (extend A.send) (orientFee n r D M) (localFee A) := by
  intro z
  obtain ⟨c,u⟩ := A.choose z
  let J := (univ : Finset (Fin M)).disjSum (A.related z)
  let v : Fin M ⊕ Point n r → Point n r := Sum.elim c id
  let R : Fin M ⊕ Point n r → ℕ := Sum.elim (fun _ => D) (fun _ => 0)
  have f : Located J R v (fun a => extend A.send a z) ((grid m k).dim z) := by
    intro a t e
    have q : A.incident z (left a) :=
      (extend_close A.regular e).mono (t.le.trans (grid_depth _ _ _))
    by_cases b : left a ∈ A.bad
    · have h : left a ∈ A.related z := mem_filter.mpr ⟨b,q⟩
      exact ⟨.inr (left a),by simp [J,h],Close.self _ _⟩
    exact ⟨.inl (A.msg (left a)),by simp [J],u _ b q⟩
  refine (orientation_bound f).trans_eq ?_
  simp [J,R,sum_disjSum,orientFee,localFee]

lemma degree_fees : ByDegree (grid m k) (localFee A) (degreeFee n r k A.bad.card) := by
  intro i
  let W := univ.filter (fun z => (grid m k).dim z = i)
  calc
    _ = ∑ z ∈ W, (A.related z).card * facesCost n r i 0 := by
      exact sum_congr rfl fun z h => by rw [← (mem_filter.mp h).2]; rfl
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.cost W) (faces_nonneg _ _ _ _)

end
end Channel.Overlap
