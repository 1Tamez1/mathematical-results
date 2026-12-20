import Channel.FullSpan

/-! Taking the two strict margins to zero together. The same sharp
inequality is necessary even when the code is only good at full
volume. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

open Filter Topology

lemma adjust (d : 0 < δ) (u : (n:ℝ)*(2*ε) < 1)
    (p : 1+L*((n+1:ℝ)*(2*ε)-1) < (m+1:ℝ)*(2*δ)) :
    ∃ h ρ : ℝ, 2*ε < h ∧ (n:ℝ)*h < 1 ∧ 0 < ρ ∧ ρ < δ ∧
      1+L*((n+1:ℝ)*h-1) < (m+1:ℝ)*(2*ρ) := by
  let S := {s : ℝ | (n:ℝ)*(2*ε+s) < 1 ∧ 0 < δ-s ∧
    1+L*((n+1:ℝ)*(2*ε+s)-1) < (m+1:ℝ)*(2*(δ-s))}
  have s₁ : IsOpen {s : ℝ | (n:ℝ)*(2*ε+s) < 1} := isOpen_lt (by fun_prop) continuous_const
  have s₂ : IsOpen {s : ℝ | 0 < δ-s} := isOpen_lt continuous_const (by fun_prop)
  have s₃ : IsOpen {s : ℝ | 1+L*((n+1:ℝ)*(2*ε+s)-1) < (m+1:ℝ)*(2*(δ-s))} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h : IsOpen S := s₁.inter (s₂.inter s₃)
  have a : (0:ℝ) ∈ S := by simpa only [S,Set.mem_setOf,add_zero,sub_zero] using And.intro u ⟨d,p⟩
  have b : S ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (h.mem_nhds a)
  obtain ⟨s,w,z⟩ := Filter.nonempty_of_mem (inter_mem b self_mem_nhdsWithin)
  have f : 0 < s := z
  exact ⟨_,_,lt_add_of_pos_right _ f,w.1,w.2.1,sub_lt_self _ f,w.2.2⟩

theorem limit (a : Pass C (uniform r) ε δ 0) (t : 0 < ε) (d : 0 < δ) (l : 1 ≤ L)
    (o : 0 < k) (q : 0 < m) (b : (m:ℝ)*(2*δ) < 1)
    (u : (n:ℝ)*(2*ε) < 1) (v : 1 ≤ (n+1:ℝ)*(2*ε))
    (e : (n+1)^r = M*(m+1)^k) :
    (m+1:ℝ)*(2*δ) ≤ 1 + L*((n+1:ℝ)*(2*ε)-1) := by
  by_contra! p
  obtain ⟨h,ρ,x,y,j,k',f⟩ := adjust d u p
  have r : 1 ≤ (n+1:ℝ)*h := v.trans (mul_le_mul_of_nonneg_left x.le (by positivity))
  have g : 1 ≤ (m+1:ℝ)*(2*ρ) :=
    (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans l) (sub_nonneg.mpr r))).trans f.le
  have w : (m:ℝ)*(2*ρ) < 1 :=
    lt_trans (mul_lt_mul_of_pos_left (by linarith : 2*ρ < 2*δ) (by positivity)) b
  obtain ⟨B,_,_,_,s⟩ := a.extend_zero l t.le
  exact f.not_ge (span (s ρ j.le k') j (zero_le_one.trans l) o q g w e
    (by linarith) x y.le r).le

end
end Channel.Saturation
