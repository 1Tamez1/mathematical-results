import Constants.ScreenPair
import Constants.ShiftHit

/-! The kernel of one wider matrix projects injectively onto the old coordinates
and keeps its distance. This buys a one-dimensional atom estimate. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma coordinate (p : Nat.Primes) (rob : Robust A m) {y : X → ℤ}
    (fr : Fresh A m y) {v : X ⊕ Unit → PF p}
    (hv : v ∈ LinearMap.ker (over (PF p) (wide A (col1 y))).mulVecLin)
    (bad : (supp (v ∘ Sum.inl)).card < m) : v = 0 := by
  let K := PF p
  let u := v ∘ Sum.inl
  let c := v (.inr ())
  have sum : over K A *ᵥ u + c • vec K y = 0 := by
    ext i
    have row : (over K (wide A (col1 y)) *ᵥ v) i = 0 :=
      congrFun (show over K (wide A (col1 y)) *ᵥ v = 0 from hv) i
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_unique] at row
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm c]
    exact row
  have cz : c = 0 := by
    by_contra ne
    apply fr p _ bad
    apply ((rows K Aᵀ (supp u)).smul_mem_iff ne).mp
    rw [eq_neg_of_add_eq_zero_right sum]
    exact (rows K Aᵀ (supp u)).neg_mem (product_support u)
  rw [cz,zero_smul,add_zero] at sum
  have uz : u = 0 := by
    by_contra ne
    exact bad.not_ge (rob p u sum ne)
  ext (i|i)
  · exact congrFun uz i
  cases i;exact cz

theorem single_projection {h k : ℕ} (p : Nat.Primes) (rob : Robust A m)
    {y : X → ℤ} (fr : Fresh A m y)
    (z : ℤ) (ph : 0 < h) (room : h*1 ≤ m) (ev : a*h = 2*k) :
    pr (fun w : Seeds X a => vec (PF p) (rim (signal w) z) ∈ rspace (PF p) (wide A (col1 y))) ≤
      (invp p + 1/√(3*k+1:ℝ))^1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let K := PF p
  let P (w : Seeds X a) := vec K (rim (signal w) z) ∈ rspace K (wide A (col1 y))
  by_cases haveP : ∃ w, P w
  · obtain ⟨w₀,h₀⟩ := haveP
    let B := over K (wide A (col1 y))
    let W := LinearMap.ker B.mulVecLin
    let L : (X ⊕ Unit → K) →ₗ[K] (X → K) := LinearMap.funLeft K K Sum.inl
    let U := W.map L
    have lo : 1 ≤ finrank K W := by
      have l := B.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_pi,Fintype.card_sum,Fintype.card_unit] at l
      have up : finrank K (LinearMap.range B.mulVecLin) ≤ Fintype.card X := B.rank_le_card_height
      unfold W;omega
    have hu : 1 ≤ finrank K U := by
      let g : W →ₗ[K] U := LinearMap.codRestrict _ (L.domRestrict W)
        (fun v => ⟨v.val,v.property,rfl⟩)
      have inj : Function.Injective g := by
        intro u v e
        have eq : L (u.val - v.val) = 0 := by
          rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val e
        apply Subtype.ext
        apply sub_eq_zero.mp
        apply coordinate p rob fr (W.sub_mem u.property v.property)
        change (supp (L (u.val - v.val))).card < m
        rw [eq];simp [supp]; omega
      exact lo.trans (LinearMap.finrank_le_finrank_of_injective inj)
    obtain ⟨V,sub,sz⟩ := subcode hu
    have dist : Far V m := by
      intro v hv ne
      obtain ⟨z,hz,rfl⟩ := sub hv
      by_contra! small
      rw [coordinate p rob fr hz small,map_zero] at ne
      contradiction
    apply le_trans _ (coset_bound (p:=p.val) (W:=V) (-signal w₀) dist sz (by decide) ph room ev)
    apply pr_mono
    intro w hw v
    obtain ⟨z₀,hz,eq⟩ := sub v.property
    have cut : rspace K (wide A (col1 y)) ≤ orth z₀ := by
      exact rows_le.mpr fun i _ => congrFun (show B *ᵥ z₀ = 0 from hz) i
    have hit := cut ((rspace K (wide A (col1 y))).sub_mem hw h₀)
    rw [←vec_sub] at hit
    change vec K (rim (signal w) z - rim (signal w₀) z) ⬝ᵥ z₀ = 0 at hit
    simp only [rim,dotProduct,Fintype.sum_sum_type,vec,Pi.sub_apply,Sum.elim_inl,Sum.elim_inr,
      sub_self,Int.cast_zero,zero_mul,sum_const_zero,add_zero] at hit
    rw [←eq,←sub_eq_add_neg]
    exact hit
  rw [pr_false (show ∀ w, ¬P w from not_exists.mp haveP)]
  exact pow_nonneg (add_nonneg (invp_pos _).le (by positivity)) _

end
end BD.Optim.Duplex
