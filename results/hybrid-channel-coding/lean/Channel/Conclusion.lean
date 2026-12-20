import Channel.Literal

/-! Theorem 1 with all quantifiers, powers, attained minimum sizes
and the single uniform witness. A code is always defined on the cube
subtype and outputs a point of the cube on every real reading. -/
namespace Channel.Domain
noncomputable section

/-- All scales and dimensions. In order, A is the all-points minimum,
B the worst-prior minimum, and V the fixed volume-law minimum. -/
theorem main (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p : ℝ,
    1 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 ≤ p → p ≤ 1/2 →
    let N := 1/ε
    let U := max (max (max 1 (N^r*δ^k)) (N^r/N^k)) ((N*δ/L)^r)
    let T := if k = 0 then N^r else if r ≤ k ∨ (p = 0 ∧ 0 < δ) then U
      else if p = 0 then (if k = 1 then N^(r-1) else 1)
      else max (max 1 (N^r*δ^k))
        ((insert (N^(r-k)) ((Finset.Icc 1 k).image
          (fun j => N^(r-j+1) * (δ * max 1 (1/(L*p^(1/(j:ℝ)))))^(k-j+1)))).min'
            ⟨_,Finset.mem_insert_self _ _⟩)
    let A := Mall r k L ε δ
    let B := Mp r k L ε δ p
    let V := Mvol r k L ε δ p
    IsLeast {M | Everywhere r k L ε δ M} A ∧
    IsLeast {M | ForEveryLaw r k L ε δ p M} B ∧
    IsLeast {M | Budget (volumeLaw r) k L ε δ p M} V ∧
    1 ≤ V ∧ V ≤ B ∧ B ≤ A ∧
    U ≤ D*A ∧ (A:ℝ) ≤ D*U ∧
    T ≤ D*V ∧ (B:ℝ) ≤ D*T ∧
    (∀ M, Budget (volumeLaw r) k L ε δ p M → T ≤ D*M) ∧
    (r = 0 ∨ 1/2 ≤ ε ∨ (r ≤ k ∧ δ ≤ ε) → A = 1 ∧ B = 1) ∧
    ((k = 0 ∨ 1/2 ≤ δ) → A = ⌈1/(2*ε)⌉₊^r ∧
      B = ⌈(1-p)*(⌈1/(2*ε)⌉₊:ℝ)^r⌉₊) ∧
    (δ = 0 → 2 ≤ k ∨ (1 ≤ k ∧ 0 < p) → B = 1) := by
  refine ⟨factor r k,factor_one r k,?_⟩
  intro L ε δ p l t v d z a b
  have h : Admissible L ε δ p := ⟨l,t,v,d,z,a,b⟩
  obtain ⟨g,f,w,minV,hV,hB⟩ := sizes r k h
  obtain ⟨e,q⟩ := expressions r k h
  obtain ⟨⟨_,_,u⟩,⟨_,c,y⟩,j⟩ := least_sizes r k h
  dsimp only
  rw [← q,← e]
  have low (M) (s : Budget (volumeLaw r) k L ε δ p M) :
      riskPrice r k (1/ε) L δ p ≤ factor r k * M := by
    obtain ⟨C,m⟩ := (volume_iff h).mp s
    exact j M C m
  exact ⟨g,f,w,minV,hV,hB,c,y,low _ w.1,u,low,endpoints r k h⟩

end
end Channel.Domain
