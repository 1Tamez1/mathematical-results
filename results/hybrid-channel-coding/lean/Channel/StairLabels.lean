import Channel.StairDust

/-! Separate the positive dyadic heights belonging to countably many
grid labels. Excluding countably many ratios suffices. -/
namespace Channel.Modulus
open MeasureTheory
open scoped Classical
noncomputable section

instance paletteCount : Countable ↥palette := palette_countable.to_subtype

def forbidden : Set ℝ :=
  Set.range (fun p : ℕ × ↥palette × ↥palette =>
    (p.2.1.val / p.2.2.val)^((p.1:ℝ)⁻¹))

structure Divider where
  scale : ℝ
  pos : 0 < scale
  unit : scale ≤ 1
  avoid : scale ∉ forbidden

theorem divider_exists : Nonempty Divider := by
  by_contra v
  have t : Set.Ioc (0:ℝ) 1 ⊆ forbidden := fun x hx =>
    by_contra fun e => v ⟨x,hx.1,hx.2,e⟩
  have q := ((show forbidden.Countable from Set.countable_range _).mono t).measure_zero volume
  simp at q

namespace Divider

variable (b : Divider) {ι : Type} [Countable ι]

lemma distinct {i j : ℕ} (u : i < j) (x y : ↥palette) :
    b.scale^i * x.val ≠ b.scale^j * y.val := by
  intro eq
  have p := b.pos
  have v : 0 < y.val := y.property.2
  have e : x.val / y.val = b.scale^(j-i) := by
    rw [div_eq_iff v.ne']
    apply mul_left_cancel₀ (pow_pos p i).ne'
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le u.le]
    exact eq
  have g : (x.val/y.val)^(((j-i:ℕ):ℝ)⁻¹) = b.scale := by
    rw [e,Real.pow_rpow_inv_natCast p.le (Nat.sub_pos_of_lt u).ne']
  exact b.avoid ⟨(j-i,x,y),g⟩

def size (i : ι) := b.scale^(number ι i) / 4

lemma size_pos (i : ι) : 0 < b.size i := by
  have := b.pos
  unfold size; positivity

lemma size_le (i : ι) : b.size i ≤ 1 / 4 :=
  div_le_div_of_nonneg_right (pow_le_one₀ b.pos.le b.unit) (by norm_num)

def stamp (p : ι × ↥palette) := b.size p.1 * p.2.val

lemma stamp_injective : Function.Injective (b.stamp (ι:=ι)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ g
  change b.size i * x.val = b.size j * y.val at g
  have z : b.scale^(number ι i) * x.val = b.scale^(number ι j) * y.val := by
    unfold size at g
    linarith
  have u : number ι i = number ι j := by
    rcases lt_trichotomy (number ι i) (number ι j) with h|h|h
    · exact (b.distinct h x y z).elim
    · exact h
    exact (b.distinct h y x z.symm).elim
  have v : i = j := (show Function.Injective (number ι) from
    Classical.choose_spec (Countable.exists_injective_nat ι)) u
  subst j
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (b.size_pos i).ne' g))

end Divider
end
end Channel.Modulus

