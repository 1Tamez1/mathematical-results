import Channel.SquareExact

/-! A finite scalar test at zero noise. For all-points recovery
hit every rectangle spanned by vertices whose values straddle a
reading. For recovery up to a null set separate the gaps from the
ties. At each occupied reading only the tied vertices are required. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool}

abbrev Node (r n : ℕ) := Grid r (n+1)

def Between (a b c : Node r n) :=
  ∀ i, Square.Seg (a i) (b i) (c i)

def Cross (exactly : Bool) (F : Node r n → ℝ) (s : ℝ) (a b : Node r n) :=
  F a ≤ s ∧ s ≤ F b ∧ (exactly = true ∨ a = b ∨ s ∉ Set.range F)

def Hits (exactly : Bool) (F : Node r n → ℝ) (s : ℝ) (D : Fin M → Node r n) :=
  ∀ a b, Cross exactly F s a b → ∃ j, Between a b (D j)

def Display (exactly : Bool) (F : Node r n → ℝ) (M : ℕ) :=
  ∀ s, ∃ D : Fin M → Node r n, Hits exactly F s D

def Plan (exactly : Bool) (r n M : ℕ) :=
  ∃ F : Node r n → ℝ, (∀ a, F a ∈ Set.Icc (0:ℝ) 1) ∧ Display exactly F M

def Room (n : ℕ) (ε : ℝ) := (n:ℝ)*(2*ε) < 1 ∧ 1 < (n+1:ℝ)*(2*ε)

lemma Between.same {a b : Node r n} (g : Between a a b) : b = a :=
  funext fun i => (g i).same

lemma Plan.positive (p : Plan exactly r n M) : 0 < M := by
  obtain ⟨F,_,d⟩ := p
  obtain ⟨D,g⟩ := d (F 0)
  obtain ⟨i,_⟩ := g 0 0 ⟨le_rfl,le_rfl,Or.inr (Or.inl rfl)⟩
  exact Nat.zero_lt_of_lt i.isLt

lemma room_ceil (u : 0 < ε) (h : Room n ε) : n+1 = ⌈1/(2*ε)⌉₊ := by
  have a := Nat.lt_ceil.mpr ((lt_div_iff₀ (by positivity)).mpr h.1)
  have b : ⌈1/(2*ε)⌉₊ ≤ n+1 := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr
    (by push_cast; exact h.2.le))
  omega

variable {F : Node r n → ℝ}

lemma shift (h : Display exactly F M) {c : ℝ} (p : 0 < c) :
    Display exactly (fun a => c*F a) M := by
  intro t
  obtain ⟨D,d⟩ := h (t/c)
  refine ⟨D,fun a b w => d a b ⟨?_,?_,?_⟩⟩
  · rw [le_div_iff₀ p,mul_comm]
    exact w.1
  · rw [div_le_iff₀ p,mul_comm]
    exact w.2.1
  rcases w.2.2 with z|z|z
  · exact Or.inl z
  · exact Or.inr (Or.inl z)
  refine Or.inr (Or.inr (fun q => z ?_))
  obtain ⟨a,g⟩ := q
  exact ⟨a,by dsimp only; rw [g,mul_div_cancel₀ _ p.ne']⟩

lemma Display.weaken (h : Display true F M) : Display false F M := by
  intro t
  obtain ⟨D,e⟩ := h t
  exact ⟨D,fun a b q => e a b ⟨q.1,q.2.1,Or.inl rfl⟩⟩

lemma avoid (F : Node r n → ℝ) {Z : Set ℝ} (v : volume Z = 0)
    {s : ℝ} (w : s ∉ Set.range F) :
    ∃ t ∉ Z, ∀ a b, F a ≤ s → s ≤ F b → F a ≤ t ∧ t ≤ F b := by
  let S := (univ : Finset (Node r n)).filter fun a => s ≤ F a
  by_cases q : S.Nonempty
  · obtain ⟨x,g,u⟩ := S.exists_min_image F q
    have e : s < F x := lt_of_le_of_ne (mem_filter.mp g).2 (fun p => w ⟨x,p.symm⟩)
    obtain ⟨t,⟨b,c⟩,d⟩ := Square.no_gap _ _ e Z v
    exact ⟨t,d,fun _ y a r => ⟨a.trans b.le,c.le.trans (u y (mem_filter.mpr ⟨mem_univ _,r⟩))⟩⟩
  obtain ⟨t,_,g⟩ := Square.no_gap 0 1 zero_lt_one Z v
  exact ⟨t,g,fun _ y _ r => (q ⟨y,mem_filter.mpr ⟨mem_univ _,r⟩⟩).elim⟩

end
end Channel.ScalarPlan
