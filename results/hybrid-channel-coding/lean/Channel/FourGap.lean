import Channel.ScalarGroup

/-! Five symbols at full volume, for every prior and with a diffuse
public seed. Six are necessary and sufficient on the whole cube
and for finite public randomness, even at zero noise. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n : ℕ}

lemma left {a b : Node r n} : Between a b a := by
  intro i
  rcases le_total (a i) (b i) with h|h
  · exact Or.inl ⟨le_rfl,h⟩
  exact Or.inr ⟨h,le_rfl⟩

lemma right {a b : Node r n} : Between a b b := by
  intro i
  rcases le_total (a i) (b i) with h|h
  · exact Or.inl ⟨h,le_rfl⟩
  exact Or.inr ⟨le_rfl,h⟩

lemma middle_hit {a b : Four} (p : group a ≤ 1) (q : 1 < group b) :
    ∃ c ∈ middleSet, Between a b c := by
  by_cases w : a = pivot
  · exact ⟨a,w ▸ mem_insert_self _ _,left⟩
  have t : degree a ≤ 1 := by unfold group at p; simp only [if_neg w] at p; split_ifs at p <;> omega
  have s : 1 ≤ degree b := by unfold group at q; split_ifs at q <;> omega
  obtain ⟨S,j,y⟩ := mid_set _ _ t s
  have g : support (vector S) = S := by
    ext i
    simp [support,vector]
  exact ⟨_,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,by rw [degree,g,j]⟩),y⟩

lemma four_table (t : ℕ) (u : t < 4) :
    ∃ D : Fin 5 → Four, ∀ a b, group a ≤ t → t < group b → ∃ j, Between a b (D j) := by
  interval_cases t
  · obtain ⟨D,g⟩ := pad _ (five 0)
    have f : group 0 = 0 := by decide
    refine ⟨D,fun a b p _ => ?_⟩
    obtain ⟨i,u⟩ := g a (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact ⟨i,by rw [u]; exact left⟩
  · obtain ⟨D,g⟩ := pad _ middle_five
    refine ⟨D,fun a b p q => ?_⟩
    obtain ⟨c,v,w⟩ := middle_hit p q
    obtain ⟨i,u⟩ := g _ v
    exact ⟨i,by rw [u]; exact w⟩
  · obtain ⟨D,g⟩ := pad _ (five (fun _ => 1))
    have f : group (fun _ => 1) = 3 := by decide
    refine ⟨D,fun a b _ q => ?_⟩
    have d : group b ≤ 3 := by unfold group; split_ifs <;> decide
    obtain ⟨i,u⟩ := g b (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact ⟨i,by rw [u]; exact right⟩
  refine ⟨fun _ => pivot,fun a b _ q => ?_⟩
  have d : group b ≤ 3 := by unfold group; split_ifs <;> decide
  omega

theorem four_plan : Plan false 4 1 5 := by
  apply plan_of_tests (f:=group)
  intro w
  obtain ⟨D,g⟩ := pad _ (five w)
  have d : group w < 4 := by unfold group; split_ifs <;> decide
  refine ⟨⟨D,fun a b p q y => ?_⟩,four_table _ d⟩
  have z := y.resolve_left (by decide)
  subst b
  obtain ⟨i,v⟩ := g a (mem_filter.mpr ⟨mem_univ _,le_antisymm p q⟩)
  exact ⟨i,by rw [v]; exact left⟩

theorem four_gap {L ε : ℝ} (l : 1 ≤ L) (u : 1/4 < ε) (v : ε < 1/2) :
    Mall 4 1 L ε 0 = 6 ∧ Mpub 4 1 L ε 0 0 = 6 ∧
    Domain.Mvol 4 1 L ε 0 0 = 5 ∧ Mp 4 1 L ε 0 0 = 5 ∧ Mlot 4 1 L ε 0 0 = 5 := by
  obtain ⟨a,b,_⟩ := binary (r:=4) (by decide) l u v
  have t := result false 4 1
  have w : optimum false 4 1 = 5 := le_antisymm (t.2.2.2 5 four_plan) (weak_four t.1)
  have f : Room 1 ε := by norm_num [Room]; constructor <;> linarith
  obtain ⟨_,_,p,q,r⟩ := ScalarPlan.exact 4 l (by linarith) (by linarith) f
  exact ⟨a,b,p.trans w,q.trans w,r.trans w⟩

end
end Channel.ScalarPlan
