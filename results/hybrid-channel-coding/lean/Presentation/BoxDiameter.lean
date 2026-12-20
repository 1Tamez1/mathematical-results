import Presentation.BoxConverse

/-! Exact upper bound on the number of grid points in a set of small
maximum-norm diameter. Unit-step control yields a global bound. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {M : ℕ}

variable (A : Encoder n r m k d M)

variable {x y : Point n r}

lemma Gap.split {i j : Fin (n+1)} (a : Gap (d+1) i j) :
    ∃ b, Gap d i b ∧ Gap 1 b j := by
  unfold Gap at *
  rcases lt_trichotomy i.val j.val with u|u|u
  · exact ⟨⟨j.val-1,by omega⟩,by simp; omega⟩
  · exact ⟨j,by omega⟩
  · exact ⟨⟨j.val+1,by omega⟩,by simp; omega⟩

lemma Close.split (a : Close (d+1) x y) :
    ∃ z, Close d x z ∧ Close 1 z y := by
  induction r with
  | zero => exact ⟨(),trivial,trivial⟩
  | succ r ih =>
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    rw [Close] at a
    obtain ⟨u,v,w⟩ := ih a.1
    obtain ⟨b,h,q⟩ := a.2.split
    exact ⟨(u,b),⟨v,h⟩,⟨w,q⟩⟩

lemma Close.zero (a : Close 0 x y) : x = y := by
  induction r with
  | zero => cases x; cases y; rfl
  | succ r ih =>
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    rw [Close] at a
    refine Prod.ext (ih a.1) (Fin.ext ?_)
    have := a.2
    unfold Gap at *
    simp
    omega

lemma Close.full (x y : Point n r) : Close n x y := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    exact ⟨ih s t,by unfold Gap; omega⟩

lemma UnitSteps.global {f : Point n r → Point m k} (h : UnitSteps f) (a : Close d x y) :
    Close d (f x) (f y) := by
  induction d generalizing x y with
  | zero => rw [a.zero]; exact Close.self _ _
  | succ d ih =>
    obtain ⟨z,u,v⟩ := a.split
    exact (ih u).step (h _ _ v)

lemma Gap.bound (S : Finset (Fin (n+1))) (h : ∀ i ∈ S, ∀ j ∈ S, Gap d i j) :
    S.card ≤ d+1 := by
  obtain p|p := S.eq_empty_or_nonempty
  · simp [p]
  let b := S.min' p
  have t (i) (a : i ∈ S) : b.val ≤ i.val := Finset.min'_le S i a
  have u := min'_mem S p
  rw [← card_range (d+1)]
  refine card_le_card_of_injOn (fun i => i.val-b.val) (fun i a => mem_range.mpr ?_) ?_
  · have e := (h i a b u).1
    change i.val - b.val < d+1
    omega
  intro i a j c e
  have := t i a
  have := t j c
  apply Fin.ext
  dsimp at e
  omega

lemma Close.bound (S : Finset (Point n r)) (h : ∀ i ∈ S, ∀ j ∈ S, Close d i j) :
    S.card ≤ (d+1)^r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact card_le_one.mpr fun a _ b _ => by cases a; cases b; rfl
  | succ r ih =>
    let U := S.image Prod.fst
    let V := S.image Prod.snd
    have e : S ⊆ U ×ˢ V :=
      fun x a => mem_product.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ a⟩
    refine (card_le_card e).trans ?_
    rw [card_product,pow_succ]
    refine Nat.mul_le_mul (ih U ?_) (Gap.bound V ?_)
    · intro i a j b
      obtain ⟨⟨x,u⟩,t,rfl⟩ := mem_image.mp a
      obtain ⟨⟨y,v⟩,s,rfl⟩ := mem_image.mp b
      have := h _ t _ s
      rw [Close] at this
      exact this.1
    · intro i a j b
      obtain ⟨⟨x,u⟩,t,rfl⟩ := mem_image.mp a
      obtain ⟨⟨y,v⟩,s,rfl⟩ := mem_image.mp b
      have := h _ t _ s
      rw [Close] at this
      exact this.2

end
end Presentation.Mesh
