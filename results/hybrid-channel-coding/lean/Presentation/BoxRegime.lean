import Presentation.BoxBills

/-! If the uniform bound fails, some positive-dimensional mesh must
carry a substantial exceptional cost. The volume bound covers larger
exceptional fractions, including equality at the threshold. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d e i j M B : ℕ} {R : ℕ → ℕ} {a : ℝ}

def Window (w U p a m Z : ℝ) (j s : ℕ) :=
  ∃ x : ℝ, 0 < x ∧ x ≤ m ∧ a ≤ U * (2 * w * x)^s ∧ a * x^j ≤ p * Z^j

def Witness (n r m k d M B : ℕ) :=
  ∃ j, 0 < j ∧ j ≤ k ∧ Window (width n d) (loadRatio n r k d M)
    (fraction n r B) (quota r k) m (n+1:ℕ) j (k-j+1)

variable (A : Encoder n r m k d M)

include A in
lemma Encoder.slack (c : loadRatio n r k d M < quota r k) :
    Slack (width n d) (loadRatio n r k d M) (quota r k) := by
  have y : (1:ℝ) ≤ M := by exact_mod_cast A.positive
  have v := width_pos n d
  refine ⟨v,?_,mul_pos (by linarith) (pow_pos v _),c⟩
  by_contra! h
  have t : 1 ≤ loadRatio n r k d M := one_le_mul_of_one_le_of_one_le y (one_le_pow₀ h.le)
  linarith [quota_small r k]

lemma Encoder.large (h : k ≤ r)
    (b : fraction n r A.bad.card ≤ 1/2)
    (z : quota r k ≤ fraction n r A.bad.card)
    (c : loadRatio n r k d M < quota r k) :
    Witness n r m k d M A.bad.card := by
  have u := A.slack c
  have v := A.volume_ratio h
  have t : quota r k ≤ loadRatio n r k d M * (width n d * (min n m+1:ℕ))^k :=
    by linarith [quota_small r k]
  have kp : 0 < k := by
    by_contra! x
    have hx : k = 0 := by omega
    subst k
    rw [pow_zero,mul_one] at t
    exact c.not_ge t
  have mp : 0 < m := by
    by_contra! x
    rw [show min n m+1 = 1 by omega,Nat.cast_one,mul_one] at t
    exact c.not_ge (t.trans (mul_le_of_le_one_right u.up.le (pow_le_one₀ u.wp.le u.small)))
  refine ⟨1,by omega,kp,((min n m+1:ℕ):ℝ)/2,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show min n m + 1 ≤ m * 2 by omega)
  · rwa [Nat.sub_add_cancel kp,show 2*width n d*(((min n m+1:ℕ):ℝ)/2) =
        width n d * (min n m+1:ℕ) by ring]
  rw [pow_one,pow_one]
  refine mul_le_mul z ?_ (by positivity) ((quota_pos r k).le.trans z)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show min n m + 1 ≤ (n+1)*2 by omega)

lemma Encoder.witness (h : k ≤ r)
    (b : fraction n r A.bad.card ≤ 1/2)
    (c : loadRatio n r k d M < quota r k) :
    Witness n r m k d M A.bad.card := by
  by_cases z : quota r k ≤ fraction n r A.bad.card
  · exact A.large h b z c
  obtain ⟨R,v,t⟩ := (A.slack c).tune k
  have e := A.converse h v (v.pos _)
  unfold uniformCost errorCost at e
  obtain ⟨j,u,y⟩ := exceed e (absorbed h t)
  obtain ⟨l,w⟩ := required h (v.pos j) u y
  have p : 0 < j := by
    by_contra! q
    rw [show j = 0 by omega,pow_zero,pow_zero,mul_one,mul_one] at w
    exact z w.le
  exact ⟨j,p,u,R j,by exact_mod_cast v.pos j,
    by exact_mod_cast l.resolve_left p.ne',(t.reverse j p u).le,w.le⟩

end
end Presentation.Mesh
