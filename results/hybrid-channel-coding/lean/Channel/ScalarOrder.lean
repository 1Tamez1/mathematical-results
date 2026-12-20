import Channel.ScalarProfile

/-! Only comparisons between vertex values matter. At an occupied
value check the appropriate tied constraints. Immediately to its
right check the single open gap. Both tests are finite. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

variable {α β : Type} [LinearOrder α] [LinearOrder β]

def Tests (exactly : Bool) (f : Node r n → α) (M : ℕ) :=
  ∀ w : Node r n,
    (∃ D : Fin M → Node r n, ∀ a b, f a ≤ f w → f w ≤ f b →
      (exactly = true ∨ a = b) → ∃ j, Between a b (D j)) ∧
    ∃ D : Fin M → Node r n, ∀ a b, f a ≤ f w → f w < f b → ∃ j, Between a b (D j)

lemma transfer {f : Node r n → α} {g : Node r n → β}
    (h : ∀ i j, f i ≤ f j ↔ g i ≤ g j) : Tests exactly f M ↔ Tests exactly g M := by
  have t (i j) : f i < f j ↔ g i < g j := by rw [← not_le,← not_le,h]
  simp only [Tests,h,t]

lemma stratum (F : Node r n → ℝ) (w : Node r n) :
    ∃ t, F w < t ∧ ∀ z, F w < F z → t < F z := by
  let S := univ.filter fun z => F w < F z
  by_cases q : S.Nonempty
  · obtain ⟨x,g,u⟩ := S.exists_min_image F q
    obtain ⟨t,a,b⟩ := exists_between (mem_filter.mp g).2
    exact ⟨t,a,fun z p => b.trans_le (u z (mem_filter.mpr ⟨mem_univ _,p⟩))⟩
  exact ⟨F w+1,by linarith,fun z p => (q ⟨z,mem_filter.mpr ⟨mem_univ _,p⟩⟩).elim⟩

theorem Display.tests (h : Display exactly F M) : Tests exactly F M := by
  intro w
  obtain ⟨A,a⟩ := h (F w)
  obtain ⟨t,p,q⟩ := stratum F w
  obtain ⟨B,b⟩ := h t
  have z : t ∉ Set.range F := by
    rintro ⟨i,rfl⟩
    exact (lt_irrefl _ (q i p))
  refine ⟨⟨A,fun i j u v e => a i j ⟨u,v,?_⟩⟩,
    B,fun i j u v => b i j ⟨u.trans p.le,(q j v).le,Or.inr (Or.inr z)⟩⟩
  tauto

theorem Tests.display (h : Tests exactly F M) : Display exactly F M := by
  intro s
  by_cases v : s ∈ Set.range F
  · obtain ⟨w,rfl⟩ := v
    obtain ⟨D,g⟩ := (h w).1
    refine ⟨D,fun i j u => g i j u.1 u.2.1 ?_⟩
    rcases u.2.2 with z|z|z
    · exact Or.inl z
    · exact Or.inr z
    exact (z ⟨w,rfl⟩).elim
  let S := univ.filter fun w => F w ≤ s
  by_cases e : S.Nonempty
  · obtain ⟨w,q,g⟩ := S.exists_max_image F e
    obtain ⟨D,b⟩ := (h w).2
    have d := lt_of_le_of_ne (mem_filter.mp q).2 (fun t => v ⟨w,t⟩)
    exact ⟨D,fun i j u => b i j (g i (mem_filter.mpr ⟨mem_univ _,u.1⟩)) (d.trans_le u.2.1)⟩
  exact ⟨fun _ => 0,fun i j u => (e ⟨i,mem_filter.mpr ⟨mem_univ _,u.1⟩⟩).elim⟩

abbrev count (r n : ℕ) := (n+1)^r

def Check (exactly : Bool) (r n M : ℕ) :=
  ∃ f : Node r n → Fin (count r n), Tests exactly f M

lemma size (r n : ℕ) : Fintype.card (Node r n) = count r n := by simp [Node,Grid,count]

lemma order_map (F : Node r n → ℝ) :
    ∃ g : Node r n → Fin (count r n), ∀ i j, F i ≤ F j ↔ g i ≤ g j := by
  let S (i) := univ.filter fun j => F j < F i
  have h (i) : (S i).card < count r n := by
    rw [← size,← card_univ]
    apply card_lt_card
    exact ⟨subset_univ _,fun q => (lt_irrefl _ (mem_filter.mp (q (mem_univ i))).2)⟩
  refine ⟨fun i => ⟨_,h i⟩,fun i j => ?_⟩
  change F i ≤ F j ↔ (S i).card ≤ (S j).card
  constructor
  · exact fun a => card_le_card fun _ w => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp w).2.trans_le a⟩
  intro a
  by_contra! e
  have b : S j ⊂ S i := by
    refine ⟨fun _ w => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp w).2.trans e⟩,?_⟩
    exact fun q => (lt_irrefl _ (mem_filter.mp (q (mem_filter.mpr ⟨mem_univ j,e⟩))).2)
  exact (card_lt_card b).not_ge a

lemma plan_of_tests {f : Node r n → ℕ} (h : Tests exactly f M) : Plan exactly r n M := by
  let Q : ℝ := ((univ.sup f:ℕ):ℝ)+1
  have v : 0 < Q := by unfold Q; positivity
  let G (x) := (f x:ℝ)/Q
  have g : ∀ i j, f i ≤ f j ↔ G i ≤ G j :=
    fun i j => by simp only [G,div_le_div_iff_of_pos_right v,Nat.cast_le]
  refine ⟨G,fun a => ?_,((transfer g).mp h).display⟩
  refine ⟨div_nonneg (by positivity) v.le,div_le_one_of_le₀ ?_ v.le⟩
  have z : f a ≤ univ.sup f := le_sup (f:=f) (mem_univ _)
  exact (Nat.cast_le.mpr z).trans (le_add_of_nonneg_right zero_le_one)

theorem check_iff : Check exactly r n M ↔ Plan exactly r n M := by
  constructor
  · rintro ⟨f,w⟩
    exact plan_of_tests ((transfer (f:=f) (g:=fun x => (f x).val) (fun _ _ => Iff.rfl)).mp w)
  rintro ⟨F,_,h⟩
  obtain ⟨g,e⟩ := order_map F
  exact ⟨g,(transfer e).mp h.tests⟩

end
end Channel.ScalarPlan
