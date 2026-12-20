import Presentation.BoxAverage

/-! Tensor products of incidence complexes. All identities are finite
and use row supports of the matrices over the two element field. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {Z : Type*} {S : Cells Y} {T : Cells Z}
variable {P H : ℕ → Y → Finset Y} {Q K : ℕ → Z → Finset Z}
variable {M A : Y → Finset Y} {N B : Z → Finset Z}
variable {k l d e : ℕ}

def cross (M : Y → Finset Y) (N : Z → Finset Z) (p : Y × Z) := M p.1 ×ˢ N p.2

lemma cross_apply (M : Y → Finset Y) (N : Z → Finset Z)
    (f : Y × Z → Bit) (y : Y) (z : Z) :
    act (cross M N) f (y,z) = ∑ a ∈ M y, ∑ b ∈ N z, f (a,b) := by
  simp only [act,cross,sum_product]

lemma cancel (a : Bit) : a+a=0 := CharTwo.add_self_eq_zero _

def both (S : Cells Y) (T : Cells Z) (p : Y × Z) :=
  S.up p.1 ×ˢ {p.2} ∪ {p.1} ×ˢ T.up p.2

lemma disjoint_both (S : Cells Y) (T : Cells Z) (y : Y) (z : Z) :
    Disjoint (S.up y ×ˢ {z}) ({y} ×ˢ T.up z) := by
  rw [disjoint_left]
  rintro ⟨a,b⟩ u v
  have t : a ∈ S.up y := (mem_product.mp u).1
  have r : a = y := mem_singleton.mp (mem_product.mp v).1
  have := S.rises t
  rw [r] at this
  omega

lemma both_apply (S : Cells Y) (T : Cells Z) (f : Y × Z → Bit) (y : Y) (z : Z) :
    act (both S T) f (y,z) =
    (∑ a ∈ S.up y, f (a,z)) + ∑ b ∈ T.up z, f (y,b) := by
  unfold act both
  simp only [sum_union (disjoint_both S T y z),sum_product,sum_singleton]

lemma both_square (S : Cells Y) (T : Cells Z) (f : Y × Z → Bit) (y : Y) (z : Z) :
    act (both S T) (act (both S T) f) (y,z) = 0 := by
  rw [both_apply]
  simp only [both_apply,sum_add_distrib]
  rw [S.square (fun t => f (t,z)),T.square (fun t => f (y,t)),zero_add,add_zero,
    sum_comm,cancel]

def Cells.prod (S : Cells Y) (T : Cells Z) : Cells (Y × Z) where
  dim p := S.dim p.1+T.dim p.2
  up := both S T
  base := S.base ×ˢ T.base
  rises := by
    rintro ⟨y,z⟩ ⟨a,b⟩ u
    simp only [both,mem_union,mem_product,mem_singleton] at u
    rcases u with ⟨x,rfl⟩|⟨rfl,x⟩
    · simp [S.rises x,add_right_comm]
    simp [T.rises x,add_assoc]
  bottom := by
    rintro ⟨a,b⟩ u
    obtain ⟨c,d⟩ := mem_product.mp u
    rw [S.bottom c,T.bottom d,add_zero]
  square := fun f p => both_square S T f p.1 p.2
  ends := by
    intro f
    change (∑ p ∈ S.base ×ˢ T.base, act (both S T) f p) = 0
    rw [sum_product]
    simp only [both_apply,sum_add_distrib]
    
    rw [sum_comm]
    have a (b : Z) : (∑ x ∈ S.base, ∑ c ∈ S.up x, f (c,b)) = 0 :=
      S.ends (fun c => f (c,b))
    have b (c : Y) : (∑ x ∈ T.base, ∑ d ∈ T.up x, f (c,d)) = 0 :=
      T.ends (fun d => f (c,d))
    simp [a,b]

lemma Depth.prod (a : Depth S k) (b : Depth T l) : Depth (S.prod T) (k+l) :=
  fun p => Nat.add_le_add (a p.1) (b p.2)

lemma Degree.prod (a : Degree S d) (b : Degree T e) : Degree (S.prod T) (d+e) := by
  rintro ⟨y,z⟩
  change (S.up y ×ˢ {z} ∪ {y} ×ˢ T.up z).card ≤ d+e
  simpa only [card_union_of_disjoint (disjoint_both S T y z),card_product,card_singleton,
    mul_one,one_mul] using Nat.add_le_add (a y) (b z)

end
end Presentation.Mesh
