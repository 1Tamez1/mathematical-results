import Channel.BoxCover
import Presentation.BoxVolume

/-! The cubical version of the finite converse. The same charges used
in the ordered-tuple proof already pay for the box parity norm. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r m k d h M : ℕ} (A : Encoder n r m k d M)

lemma local_box (z : Box m k) :
    boxNorm n r ((grid m k).dim z) (fun a => extend A.send a z) ≤
      M * unitCost n r ((grid m k).dim z) d +
      (A.related z).card * unitCost n r ((grid m k).dim z) 0 := by
  obtain ⟨c,u⟩ := A.choose z
  let J := (univ : Finset (Fin M)).disjSum (A.related z)
  let v : Fin M ⊕ Point n r → Point n r := Sum.elim c id
  let R : Fin M ⊕ Point n r → ℕ := Sum.elim (fun _ => d) (fun _ => 0)
  have f : Located J R v (fun a => extend A.send a z) ((grid m k).dim z) := by
    intro a t e
    have q : A.incident z (left a) :=
      (extend_close A.regular e).mono (t.le.trans (grid_depth _ _ _))
    by_cases b : left a ∈ A.bad
    · have h : left a ∈ A.related z := mem_filter.mpr ⟨b,q⟩
      exact ⟨.inr (left a),by simp [J,h],Close.self _ _⟩
    exact ⟨.inl (A.msg (left a)),by simp [J],u _ b q⟩
  refine (located_bound f).trans_eq ?_
  simp [J,R,sum_disjSum]

lemma unit_rate (n r h d : ℕ) : unitCost n r h d ≤ rate n r d h :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg h)) _)
    (pow_nonneg (width_pos _ _).le _)

theorem covered_boxes : Bounds (extend A.send) (standard n r d M) A.localCharge := by
  intro z
  exact (local_box A z).trans (add_le_add
    (mul_le_mul_of_nonneg_left (unit_rate _ _ _ _) (by positivity))
    (mul_le_mul_of_nonneg_left (unit_rate _ _ _ _) (by positivity)))

theorem encoder_boxes {R : ℕ → ℕ} {u : ℕ} (scale : Scales R u) (hu : 0 < u) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k (standard n r d M) R +
      errorCost m k (sparseCost n r k A.bad.card) R) :=
  finite_overlap (chain_extension A.send) (covered_boxes A)
    (fun _ => mul_nonneg (by positivity) (rate_nonneg _ _ _ _))
    (fun _ => mul_nonneg (by positivity) (rate_nonneg _ _ _ _)) A.by_degree scale hu

lemma standard_estimate {ε : ℝ} (hd : width n d ≤ 5*ε) (q : h ≤ k) :
    standard n r d M h ≤ (M:ℝ) * (k+2:ℝ)^r * (5*ε)^(r-h) := by
  rw [standard,rate,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (add_le_add (by exact_mod_cast q : (h:ℝ) ≤ k) le_rfl) _)
      (pow_le_pow_left₀ (width_pos _ _).le hd _) (pow_nonneg (width_pos _ _).le _)
      (by positivity)) (by positivity)

lemma sparse_estimate {B : ℕ} {p : ℝ} (e : fraction n r B ≤ p)
    (q : h ≤ k) (v : h ≤ r) :
    sparseCost n r k B h ≤
      (mult k:ℝ) * (k+2:ℝ)^r * p * ((n+1:ℕ):ℝ)^h := by
  have t := (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ)^r)).mp e
  have b := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ h+2)
    (add_le_add (by exact_mod_cast q : (h:ℝ) ≤ k) le_rfl) r
  have u := (by unfold fraction; positivity : 0 ≤ fraction n r B).trans e
  rw [sparseCost,Nat.cast_mul,rate]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right t (by positivity))
    (mul_le_mul_of_nonneg_right b (pow_nonneg (width_pos _ _).le _))
    (rate_nonneg _ _ _ _) (by positivity)).trans_eq ?_
  have eq : ((n+1:ℕ):ℝ)^r * width n 0 ^ (r-h) = ((n+1:ℕ):ℝ)^h := by
    simp only [width,mul_zero,zero_add,Nat.cast_one,one_div,inv_pow,← div_eq_mul_inv]
    rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le v]
  calc
    _ = (mult k:ℝ) * (k+2:ℝ)^r * p * (((n+1:ℕ):ℝ)^r * width n 0 ^ (r-h)) := by ring
    _ = _ := by rw [eq]

end
end Channel.Overlap
