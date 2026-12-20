import Presentation.BoxDiameter

/-! The volume obstruction counts both message fibers and the
actual range of the regular output. No overlap theorem is needed here. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {M : ℕ}

variable (A : Encoder n r m k d M)

lemma point_count (n r : ℕ) : Fintype.card (Point n r) = (n+1)^r := by
  induction r with
  | zero =>
    change Fintype.card PUnit = _
    simp
  | succ r ih =>
    change Fintype.card (Point n r × Fin (n+1)) = _
    rw [Fintype.card_prod,ih,Fintype.card_fin,pow_succ]

lemma Encoder.targets :
    (univ.image A.send).card ≤ (min n m+1)^k := by
  apply Close.bound
  intro i a j b
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  obtain ⟨y,_,rfl⟩ := mem_image.mp b
  rcases le_total n m with t|t
  · rw [min_eq_left t]; exact A.regular.global (Close.full x y)
  rw [min_eq_right t]; exact Close.full _ _

theorem Encoder.volume :
    (n+1)^r ≤ A.bad.card + (d+1)^r * (M * (min n m+1)^k) := by
  let W := univ \ A.bad
  let V := (univ : Finset (Fin M)) ×ˢ univ.image A.send
  let f (x : Point n r) := (A.msg x,A.send x)
  have w : ∀ x ∈ W, f x ∈ V := fun x _ =>
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩
  have b (z) (_ : z ∈ V) : (W.filter (fun x => f x = z)).card ≤ (d+1)^r := by
    apply Close.bound
    intro x h y t
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨q,e⟩ := mem_filter.mp t
    have j := v.trans e.symm
    refine A.recover (mem_sdiff.mp u).2 (mem_sdiff.mp q).2 (congrArg Prod.fst j) ?_
    have s : A.send x = A.send y := congrArg Prod.snd j
    rw [s]
    exact Close.self _ _
  have g : V.card ≤ M * (min n m+1)^k := by
    unfold V
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ A.targets
  have l := (card_le_mul_card_image_of_maps_to w _ b).trans (Nat.mul_le_mul_left _ g)
  have p := card_sdiff_add_card_eq_card (subset_univ A.bad)
  rw [card_univ,point_count] at p
  rw [← p,add_comm]
  exact Nat.add_le_add_left l _

def fraction (n r B : ℕ) := (B:ℝ) / (n+1:ℕ)^r
def loadRatio (n r k d M : ℕ) := (M:ℝ) * width n d ^ (r-k)

include A in
lemma Encoder.positive : 0 < M := Nat.zero_lt_of_lt (A.msg (Classical.arbitrary _)).isLt

lemma Encoder.volume_ratio (h : k ≤ r) :
    1 ≤ fraction n r A.bad.card +
      loadRatio n r k d M * (width n d * (min n m+1:ℕ))^k := by
  have t := A.volume.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show d+1 ≤ 2*d+1 by omega) r)) _)
  have v : ((n+1:ℕ):ℝ)^r ≤ A.bad.card +
        ((2*d+1:ℕ):ℝ)^r * (M * ((min n m+1:ℕ):ℝ)^k) := by exact_mod_cast t
  rw [loadRatio,mul_pow,← mul_assoc,mul_assoc _ (width n d ^ (r-k)) (width n d ^ k),← pow_add,
    Nat.sub_add_cancel h,width,div_pow,fraction]
  rw [← mul_div_assoc,div_mul_eq_mul_div,← add_div,le_div_iff₀ (by positivity),one_mul]
  exact v.trans_eq (by ring)

end
end Presentation.Mesh
