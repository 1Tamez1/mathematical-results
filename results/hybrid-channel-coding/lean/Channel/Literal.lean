import Channel.Domain
import Channel.Statement

/-! The two formulas in the notation of the paper, with the three operational
minima on the closed cube. The constants are independent of all four
real parameters and the law. -/
namespace Channel.Domain
open MeasureTheory
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

theorem expressions (r k : ℕ) (h : Admissible L ε δ p) :
    let N := 1/ε
    let U := max (max (max 1 (N^r*δ^k)) (N^r/N^k)) ((N*δ/L)^r)
    let T := if k = 0 then N^r else if r ≤ k ∨ (p = 0 ∧ 0 < δ) then U
      else if p = 0 then (if k = 1 then N^(r-1) else 1)
      else max (max 1 (N^r*δ^k))
        ((insert (N^(r-k)) ((Finset.Icc 1 k).image
          (fun j => N^(r-j+1) * (δ * max 1 (1/(L*p^(1/(j:ℝ)))))^(k-j+1)))).min'
            ⟨_,Finset.mem_insert_self _ _⟩)
    allPrice r k N L δ = U ∧ riskPrice r k N L δ p = T := by
  have n := (one_le_div h.acc).mpr h.coarse
  dsimp only
  rw [← formula_two r k n]
  refine ⟨rfl,?_⟩
  by_cases z : k = 0
  · rw [if_pos z,riskPrice,if_pos z]
  rw [if_neg z]
  by_cases a : r ≤ k ∨ p = 0 ∧ 0 < δ
  · rw [if_pos a,same_price _ _ n h.slope h.noise h.bounded a]
  rw [if_neg a]
  by_cases b : p = 0
  · have d : δ = 0 := h.noise.eq_or_lt.resolve_right (fun v => a (Or.inr ⟨b,v⟩)) |>.symm
    rw [if_pos b,riskPrice,if_neg z,if_pos d]
    simp only [b,and_true]
  rw [if_neg b,formula_three (Nat.pos_of_ne_zero z) (lt_of_not_ge
    (fun q => a (Or.inl q))) h.noise (lt_of_le_of_ne h.risk (Ne.symm b))]

def Mvol (r k : ℕ) (L ε δ p : ℝ) :=
  minimum (Budget (volumeLaw r) k L ε δ p)

theorem sizes (r k : ℕ) (h : Admissible L ε δ p) :
    let A := Mall r k L ε δ
    let B := Mp r k L ε δ p
    let V := Mvol r k L ε δ p
    IsLeast {M | Everywhere r k L ε δ M} A ∧
    IsLeast {M | ForEveryLaw r k L ε δ p M} B ∧
    IsLeast {M | Budget (volumeLaw r) k L ε δ p M} V ∧
    1 ≤ V ∧ V ≤ B ∧ B ≤ A := by
  have l := zero_le_one.trans h.slope
  have a := Mall_attained r k δ h.slope h.acc h.coarse
  have b := Mp_attained r k δ h.slope h.acc h.coarse h.risk
  have w := (every_law_iff l h.acc.le h.noise).mpr b
  have t := w (volumeLaw r) (by infer_instance)
  have f : Budget (volumeLaw r) k L ε δ p (Mvol r k L ε δ p) :=
    min_spec ⟨_,t⟩
  refine ⟨⟨(everywhere_iff l h.acc.le h.noise).mpr a,?_⟩,
    ⟨w,?_⟩,⟨f,fun _ g => min_le_code g⟩,?_,min_le_code t,min_le_code (a.worst h.risk)⟩
  · intro M u
    exact min_le_code ((everywhere_iff l h.acc.le h.noise).mp u)
  · intro M u
    exact min_le_code ((every_law_iff l h.acc.le h.noise).mp u)
  obtain ⟨C,_⟩ := (budget_iff (by infer_instance) l h.acc.le h.noise).mp f
  exact_mod_cast code_one C

theorem volume_iff (h : Admissible L ε δ p) :
    Budget (volumeLaw r) k L ε δ p M ↔ UniformBudget r k L ε δ p M := by
  rw [budget_iff (by infer_instance) (zero_le_one.trans h.slope) h.acc.le h.noise,
    volumeLaw,val_project (uniform_prior r)]

theorem endpoints (r k : ℕ) (h : Admissible L ε δ p) :
    (r = 0 ∨ 1/2 ≤ ε ∨ (r ≤ k ∧ δ ≤ ε) →
      Mall r k L ε δ = 1 ∧ Mp r k L ε δ p = 1) ∧
    ((k = 0 ∨ 1/2 ≤ δ) → Mall r k L ε δ = ⌈1/(2*ε)⌉₊^r ∧
      Mp r k L ε δ p = ⌈(1-p)*(⌈1/(2*ε)⌉₊:ℝ)^r⌉₊) ∧
    (δ = 0 → 2 ≤ k ∨ (1 ≤ k ∧ 0 < p) → Mp r k L ε δ p = 1) := by
  refine ⟨?_,?_,?_⟩
  · rintro (a|a|a)
    · subst r
      exact one_all_and_worst (no_input _ _ _ h.slope) h.risk
    · exact coarse_exact r k δ (zero_le_one.trans h.slope) a h.risk
    exact identity_exact a.1 h.slope a.2 h.risk
  · intro v
    have q := exact_digital r k (zero_le_one.trans h.slope) h.acc h.noise h.risk
      (h.half.trans_lt (by norm_num)) v
    exact ⟨q.1,q.2.1⟩
  intro d v
  rw [d]
  exact (noiseless_one r h.acc h.coarse h.slope h.risk (Or.inr v)).2

end
end Channel.Domain
