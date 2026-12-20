import Channel.BoxPrimitive
import Channel.BoxCob

/-! A direct filling bound with constant one, independent of dimension.
In a given output orientation the swept axis must come first. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r : ℕ}

lemma base_norm (b : Bit) (h : ℕ) :
    boxNorm n r h (fun a => b * baseBit (grid n r) a) =
      if h = 0 then if b = 0 then 0 else 1 else 0 := by
  by_cases e : h = 0
  · subst h
    rw [vertex_norm]
    simp [baseBit,vertex_mem,mean_const]
  rw [if_neg e]
  apply (box_zero_iff _ _).mpr
  intro a ha
  have t : a ∉ (grid n r).base := fun v => e (ha.symm.trans ((grid n r).bottom v))
  simp [baseBit,t]

def averageFill (f : Box n r → Bit) (h : ℕ) :=
  mean (fun z : Point n r => boxNorm n r h (primitive f z))

lemma node_fill (f : Box n (r+1) → Bit) (u w : V n) (h : ℕ) :
    mean (fun x : Point n r => boxNorm n r h
      (slice (primitive f (r:=r+1) (x,u)) (atom (node w)))) ≤
    averageFill (slice f (atom (node w))) h +
      if h = 0 then boxNorm n r 0 (slice f (path u w)) else 0 := by
  have t (x : Point n r) := box_triangle (primitive (slice f (atom (node w))) x)
    (fun a => slice f (path u w) (vert x) * baseBit (grid n r) a) h
  simp only [sweep_node]
  refine (mean_mono t).trans_eq ?_
  by_cases q : h = 0 <;> simp only [averageFill,mean_add,base_norm,q,if_true,if_false,
    mean_const,vertex_norm]

lemma zero_fill (f : Box n (r+1) → Bit) :
    averageFill f 0 ≤ mean (fun w : V n => averageFill (slice f (atom (node w))) 0) +
      mean (fun w : V n => mean (fun u : V n => boxNorm n r 0 (slice f (path u w)))) := by
  change mean (fun z : Point n r × V n => boxNorm n (r+1) 0
    (primitive f (r:=r+1) z)) ≤ _
  rw [mean_prod]
  simp only [boxNorm]
  have g (u : V n) :
      mean (fun x : Point n r => mean (fun w : V n => boxNorm n r 0
        (slice (primitive f (r:=r+1) (x,u)) (atom (node w))))) ≤
      mean (fun w : V n => averageFill (slice f (atom (node w))) 0) +
      mean (fun w : V n => boxNorm n r 0 (slice f (path u w))) := by
    rw [mean_swap,← mean_add]
    exact mean_mono fun w => node_fill f u w 0
  refine (mean_mono g).trans_eq ?_
  rw [mean_add,mean_const]
  exact congrArg (_ + ·) (mean_swap _)

lemma higher_fill (f : Box n (r+1) → Bit) (h : ℕ) :
    averageFill f (h+1) ≤ mean (fun w : V n => averageFill (slice f (atom (node w))) (h+1)) +
      mean (fun w : V n => mean (fun v : V n => averageFill (slice f (path v w)) h)) := by
  change mean (fun z : Point n r × V n => boxNorm n (r+1) (h+1)
    (primitive f (r:=r+1) z)) ≤ _
  rw [mean_prod]
  simp only [boxNorm,sweep_path,mean_add]
  refine add_le_add ?_ ?_
  · conv_rhs => rw [← mean_const (X:=V n)
      (mean (fun w : V n => averageFill (slice f (atom (node w))) (h+1)))]
    apply mean_mono
    intro u
    rw [mean_swap]
    exact mean_mono fun w => by simpa using node_fill f u w (h+1)
  rw [mean_const,mean_swap]
  apply mean_mono
  intro w
  rw [mean_swap]
  exact le_rfl

theorem box_average (f : Box n r → Bit) (h : ℕ) :
    averageFill f h ≤ boxNorm n r (h+1) f := by
  induction r generalizing h with
  | zero =>
    have e (x : Point n 0) : primitive f x = 0 := by
      funext a
      simp [primitive,contract,pinH,act]
    have t : boxNorm n 0 h 0 = 0 := (box_zero_iff _ _).mpr (by simp)
    simp only [averageFill,e,t,mean_const,boxNorm,le_refl]
  | succ r ih =>
    rw [boxNorm]
    cases h with
    | zero => exact (zero_fill f).trans (add_le_add (mean_mono fun _ => ih _ _) le_rfl)
    | succ h =>
      exact (higher_fill f h).trans (add_le_add (mean_mono fun _ => ih _ _)
        (mean_mono fun _ => mean_mono fun _ => ih _ _))

theorem box_filling (f : Box n r → Bit) (h : ℕ)
    (c : ∀ a, (grid n r).dim a = h+2 → dual (grid n r) f a = 0) :
    ∃ b : Box n r → Bit, (∀ a, (grid n r).dim a = h+1 → dual (grid n r) b a = f a) ∧
      boxNorm n r h b ≤ boxNorm n r (h+1) f := by
  obtain ⟨z,e⟩ := mean_choice (fun z : Point n r => boxNorm n r h (primitive f z))
  exact ⟨primitive f z,primitive_fills f z (Nat.succ_pos h) c,e.trans (box_average _ _)⟩

end
end Channel.Overlap
