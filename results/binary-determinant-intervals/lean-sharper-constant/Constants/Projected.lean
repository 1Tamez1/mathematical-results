import Constants.SecondFresh

/-! The kernel of the wide matrix projects injectively onto the old coordinates
and keeps its distance. This buys a full square of the one-prime bound. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {C : Matrix X Bool ℤ}

lemma old_distance (p : Nat.Primes) (rob : Robust A m)
    (fr : Fresh A m (Cᵀ true)) (al : Along A (Cᵀ true) m (Cᵀ false))
    {v : X ⊕ Bool → PF p} (hv : v ∈ LinearMap.ker (over (PF p) (wide A C)).mulVecLin)
    (bad : (supp (v ∘ Sum.inl)).card < m) : v = 0 := by
  let K := PF p
  let u := v ∘ Sum.inl
  let c := v (.inr true)
  let d := v (.inr false)
  have sum : over K A *ᵥ u + c • vec K (Cᵀ true) + d • vec K (Cᵀ false) = 0 := by
    ext i
    have row : (over K (wide A C) *ᵥ v) i = 0 :=
      congrFun (show over K (wide A C) *ᵥ v = 0 from hv) i
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_bool] at row
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]
    rw [mul_comm c,mul_comm d]
    exact row
  have sm : (supp u).card < m := bad
  let R := rows K Aᵀ (supp u)
  have prod : over K A *ᵥ u ∈ R := product_support u
  have dz : d = 0 := by
    by_contra ne
    apply al p _ sm
    let V := grow R (vec K (Cᵀ true))
    apply (V.smul_mem_iff ne).mp
    rw [eq_neg_of_add_eq_zero_right sum]
    exact V.neg_mem (V.add_mem (le_grow R _ prod) (V.smul_mem c (mem_grow _ _)))
  rw [dz,zero_smul,add_zero] at sum
  have cz : c = 0 := by
    by_contra ne
    apply fr p _ sm
    apply (R.smul_mem_iff ne).mp
    rw [eq_neg_of_add_eq_zero_right sum]
    exact R.neg_mem prod
  rw [cz,zero_smul,add_zero] at sum
  have uz : u = 0 := by
    by_contra ne
    exact sm.not_ge (rob p u sum ne)
  ext (i|i)
  · exact congrFun uz i
  cases i
  · exact dz
  exact cz

theorem projected_bound {h k : ℕ} (p : Nat.Primes) (rob : Robust A m)
    (fr : Fresh A m (Cᵀ true)) (al : Along A (Cᵀ true) m (Cᵀ false))
    (y : Bool → ℤ) (ph : 0 < h) (room : h*2 ≤ m) (ev : a*h = 2*k) :
    pr (fun w : Seeds X a => vec (PF p) (Sum.elim (signal w) y) ∈ topSpan (PF p) A C) ≤
      (invp p + 1/√(3*k+1:ℝ))^2 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let K := PF p
  let P (w : Seeds X a) := vec K (Sum.elim (signal w) y) ∈ topSpan K A C
  by_cases haveP : ∃ w, P w
  · obtain ⟨w₀,h₀⟩ := haveP
    let B := over K (wide A C)
    let W := LinearMap.ker B.mulVecLin
    let L : (X ⊕ Bool → K) →ₗ[K] (X → K) := LinearMap.funLeft K K Sum.inl
    let U := W.map L
    have lo : 2 ≤ finrank K W := by
      have l := B.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_pi,Fintype.card_sum,Fintype.card_bool] at l
      have up : finrank K (LinearMap.range B.mulVecLin) ≤ Fintype.card X := B.rank_le_card_height
      unfold W;omega
    have hu : 2 ≤ finrank K U := by
      let g : W →ₗ[K] U := LinearMap.codRestrict _ (L.domRestrict W)
        (fun v => ⟨v.val,v.property,rfl⟩)
      have inj : Function.Injective g := by
        intro u v e
        have eq : L (u.val - v.val) = 0 := by
          rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val e
        apply Subtype.ext
        apply sub_eq_zero.mp
        apply old_distance p rob fr al (W.sub_mem u.property v.property)
        change (supp (L (u.val - v.val))).card < m
        rw [eq];simp [supp]; omega
      exact lo.trans (LinearMap.finrank_le_finrank_of_injective inj)
    obtain ⟨V,sub,sz⟩ := subcode hu
    have dist : Far V m := by
      intro v hv ne
      obtain ⟨z,hz,rfl⟩ := sub hv
      by_contra! small
      rw [old_distance p rob fr al hz small,map_zero] at ne
      contradiction
    apply le_trans _ (coset_bound (p:=p.val) (W:=V) (-signal w₀) dist sz (by decide) ph room ev)
    apply pr_mono
    intro w hw v
    obtain ⟨z,hz,eq⟩ := sub v.property
    have cut : topSpan K A C ≤ orth z := by
      rw [top_wide]
      exact rows_le.mpr fun i _ => congrFun (show B *ᵥ z = 0 from hz) i
    have hit := cut ((topSpan K A C).sub_mem hw h₀)
    rw [←vec_sub] at hit
    change vec K (Sum.elim (signal w) y - Sum.elim (signal w₀) y) ⬝ᵥ z = 0 at hit
    simp only [dotProduct,Fintype.sum_sum_type,vec,Pi.sub_apply,Sum.elim_inl,Sum.elim_inr,
      sub_self,Int.cast_zero,zero_mul,sum_const_zero,add_zero] at hit
    rw [←eq,←sub_eq_add_neg]
    exact hit
  rw [pr_false (show ∀ w, ¬P w from not_exists.mp haveP)]
  exact sq_nonneg _

end
end BD.Optim
