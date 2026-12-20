import Channel.ScalarCriterion
import Channel.ScalarCentral

/-! The full open two-bin interval in all dimensions. The table for
one weight hits every Boolean interval bracketing that weight. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r : ℕ} {L ε : ℝ}

def support (a : Node r 1) := univ.filter fun i => a i = 1

def vector (S : Finset (Fin r)) : Node r 1 := fun i => if i ∈ S then 1 else 0

def degree (a : Node r 1) := (support a).card

lemma binary_between {a b : Node r 1} {S : Finset (Fin r)}
    (p : support a ∩ support b ⊆ S) (q : S ⊆ support a ∪ support b) :
    Between a b (vector S) := by
  intro i
  have t := fun h j => p (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ i,h⟩,
    mem_filter.mpr ⟨mem_univ _,j⟩⟩)
  unfold vector Square.Seg
  split
  next v =>
    have u := q v
    simp only [mem_union,support,mem_filter,mem_univ,true_and] at u
    omega
  next v =>
    have e : ∀ a b : Fin 2, (a = 1 → b = 1 → False) → Square.Seg a b 0 := by
      unfold Square.Seg
      decide
    exact e (a i) (b i) (fun x y => v (t x y))

lemma mid_set (a b : Node r 1) {d : ℕ} (p : degree a ≤ d) (q : d ≤ degree b) :
    ∃ S : Finset (Fin r), S.card = d ∧ Between a b (vector S) := by
  have x : support a ∩ support b ⊆ support a := inter_subset_left
  have y : support b ⊆ support a ∪ support b := subset_union_right
  obtain ⟨S,h,g,w⟩ := exists_subsuperset_card_eq
    (x.trans (show support a ⊆ support a ∪ support b from subset_union_left))
    ((card_le_card x).trans p) (q.trans (card_le_card y))
  exact ⟨S,w,binary_between h g⟩

theorem binary_plan (r : ℕ) : Plan true r 1 (Harper.center r) := by
  obtain ⟨G,g⟩ := Harper.catalog r
  apply plan_of_tests (f:=degree)
  intro w
  let D (i) := vector (G (degree w) i)
  have f (a b : Node r 1) (p : degree a ≤ degree w) (q : degree w ≤ degree b) :
      ∃ i, Between a b (D i) := by
    obtain ⟨S,u,v⟩ := mid_set _ _ p q
    obtain ⟨i,e⟩ := g S
    rw [u] at e
    exact ⟨i,by unfold D; rw [e]; exact v⟩
  exact ⟨⟨D,fun a b p q _ => f a b p q⟩,D,fun a b p q => f a b p q.le⟩

theorem binary (p : 0 < r) (l : 1 ≤ L) (u : 1/4 < ε) (v : ε < 1/2) :
    Mall r 1 L ε 0 = r.choose (r/2) ∧ Mpub r 1 L ε 0 0 = r.choose (r/2) ∧
    IsLeast {M | Domain.Everywhere r 1 L ε 0 M} (r.choose (r/2)) := by
  have c := zero_le_one.trans l
  have d : 0 < ε := by linarith
  have a := (binary_plan r).all l d (by linarith) (by norm_num; linarith)
  have f := Harper.all_lower p c le_rfl v (min_spec ⟨_,a⟩)
  have g : Mall r 1 L ε 0 = Harper.center r := le_antisymm (min_le_code a) f
  rw [finite_size_zero]
  exact ⟨g,g,(Domain.everywhere_iff c d.le le_rfl).mpr a,
    fun _ h => Harper.all_lower p c le_rfl v ((Domain.everywhere_iff c d.le le_rfl).mp h)⟩

end
end Channel.ScalarPlan
