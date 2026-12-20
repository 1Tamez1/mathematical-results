import Presentation.BoxRealRates

/-! Count small cells in any partition on which analog outputs are
confusable. The partition may also be taken on the input side. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

variable (C : RealCode r k M L) {Y' : Type} [Fintype Y']

def RealCode.Confused (δ : ℝ) (f : Point n r → Y') :=
  ∀ x y, f x = f y → Within δ (C.analog (sample x)) (C.analog (sample y))

lemma RealCode.localCount {f : Point n r → Y'} (v : C.Confused δ f)
    (u : 0 ≤ δ) {D : Finset (Point n r)}
    (g : ∀ x, x ∉ D → C.Good ε δ (sample x)) :
    (n+1)^r ≤ D.card + (radius ε n + 1)^r * (M * Fintype.card Y') := by
  let W := univ \ D
  let a (x : Point n r) := (C.digital (sample x),f x)
  have w : ∀ x ∈ W, a x ∈ univ := fun _ _ => mem_univ _
  have b (z) (_ : z ∈ univ) :
      (W.filter (fun x => a x = z)).card ≤ (radius ε n+1)^r := by
    apply Close.bound
    intro x h y t
    obtain ⟨i,j⟩ := mem_filter.mp h
    obtain ⟨l,c⟩ := mem_filter.mp t
    have e : C.digital (sample x) = C.digital (sample y) := congrArg Prod.fst (j.trans c.symm)
    have q := g x (mem_sdiff.mp i).2 _ (v x y (congrArg Prod.snd (j.trans c.symm)))
    rw [e] at q
    exact sample_close (q.triangle (g y (mem_sdiff.mp l).2 _ (Within.self _ u)))
  have l := card_le_mul_card_image_of_maps_to w _ b
  rw [card_univ,Fintype.card_prod,Fintype.card_fin] at l
  have t := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ,point_count] at t
  rw [← t,add_comm]
  exact Nat.add_le_add_left l _

lemma RealCode.countingBound {f : Point n r → Y'} {N : ℝ}
    (v : C.Confused δ f) (u : 0 ≤ δ) (e : C.Reliable n ε δ p)
    (y : 1 ≤ ε * (n+1:ℕ)) (z : Fintype.card Y' ≤ N) :
    1 ≤ p + (3*ε)^r * (M * N) := by
  obtain ⟨D,s,g⟩ := e
  have t : ((n+1:ℕ):ℝ)^r ≤ D.card +
      ((radius ε n+1:ℕ):ℝ)^r * (M * (Fintype.card Y':ℝ)) := by
    exact_mod_cast C.localCount v u g
  have a : 0 < ε := pos_of_mul_pos_left (zero_lt_one.trans_le y) (by positivity)
  have b : ((radius ε n+1:ℕ):ℝ) ≤ 3*ε*(n+1:ℕ) := by
    rw [radius,Nat.cast_succ]
    linarith [Nat.floor_le (by positivity : 0 ≤ (ε+ε)*(n+1:ℕ))]
  have i := mul_le_mul (pow_le_pow_left₀ (by positivity) b r)
    (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ M)) (by positivity) (by positivity)
  rw [fraction,div_le_iff₀ (by positivity)] at s
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n+1:ℕ):ℝ)^r)
  rw [one_mul]
  exact (t.trans (add_le_add s i)).trans_eq (by rw [mul_pow]; ring)

end
end Presentation.Mesh
