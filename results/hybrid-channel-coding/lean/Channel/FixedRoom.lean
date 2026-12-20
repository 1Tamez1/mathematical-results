import Channel.HalfCover

/-! Finite input lists give simultaneous centers on every possible
input set. At zero risk compactness preserves the exact number. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

open Finset

lemma finite_tables (S : Set (X r))
    (h : ∀ U : Finset (X r), (U:Set (X r)) ⊆ S → (tables M (U:Set (X r)) ε).Nonempty) :
    (tables M S ε).Nonempty := by
  haveI : CompactSpace (X r) := isCompact_iff_compactSpace.mp (box_compact r)
  let T (x : S) := {g : Table r M | ∃ i, dist x.val (g i) ≤ ε}
  have c (x : S) : IsClosed (T x) :=
    (covers_closed x.val M).preimage (continuous_id.prodMk continuous_const)
  have f (u : Finset S) : (Set.univ ∩ ⋂ i ∈ u, T i).Nonempty := by
    let W := u.image Subtype.val
    have d : (W:Set (X r)) ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    obtain ⟨g,b⟩ := h W d
    exact ⟨g,Set.mem_univ _,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
      b _ (mem_image_of_mem _ hi)⟩
  obtain ⟨g,_,w⟩ := isCompact_univ.inter_iInter_nonempty T c f
  exact ⟨g,fun x hx => Set.mem_iInter.mp w ⟨x,hx⟩⟩

lemma Lists.zero_cover (a : Lists f L ε δ 0 M) (y : Vec k) :
    (tables M (room f δ y) ε).Nonempty := by
  apply finite_tables
  intro U h
  rcases U.eq_empty_or_nonempty with z|z
  · subst U
    exact ⟨fun _ => project 0,by simp [tables]⟩
  let e := (Fintype.equivFin U).symm
  have p : 0 < Fintype.card U := by simpa using card_pos.mpr z
  obtain ⟨T,g⟩ := (a _ p (fun i => (e i).val)).each p fun i => h (e i).property
  refine ⟨T,fun x hx => ?_⟩
  simpa only [Equiv.apply_symm_apply] using g (e.symm ⟨x,hx⟩)

def volumeSlots (r M : ℕ) (p : ℝ) :=
  if p = 0 then M else ⌊(M:ℝ)/(1-p)⌋₊ * 2^(r-1)

lemma Lists.pack_bound (a : Lists f L ε δ p M) (q : p < 1)
    (U : Finset (X r)) (h : (U:Set (X r)) ⊆ room f δ y) (t : Separated U ε) :
    U.card ≤ ⌊(M:ℝ)/(1-p)⌋₊ := by
  rcases U.eq_empty_or_nonempty with z|z
  · subst U
    simp
  let e := (Fintype.equivFin U).symm
  have b : 0 < Fintype.card U := by simpa using card_pos.mpr z
  have u := (a _ b (fun i => (e i).val)).pack b (fun i => h (e i).property)
    (fun i j g => e.injective (Subtype.ext (t _ (e i).property _ (e j).property g)))
  rw [Fintype.card_coe] at u
  exact Nat.le_floor ((le_div_iff₀' (sub_pos.mpr q)).mpr u)

lemma Lists.cover (a : Lists f L ε δ p M) (e : 0 ≤ ε) (q : 0 ≤ p) (b : p < 1) (y : Vec k) :
    (tables (volumeSlots r M p) (room f δ y) ε).Nonempty := by
  by_cases v : p = 0
  · subst p
    rw [volumeSlots,if_pos rfl]
    exact a.zero_cover _
  rw [volumeSlots,if_neg v]
  cases r with
  | zero =>
    have u : 0 < ⌊(M:ℝ)/(1-p)⌋₊ := Nat.le_floor ((le_div_iff₀' (sub_pos.mpr b)).mpr (by
      rw [Nat.cast_one,mul_one]
      exact (sub_le_self _ q).trans (by exact_mod_cast a.pos)))
    refine ⟨fun _ => project 0,fun x _ => ⟨⟨0,by positivity⟩,?_⟩⟩
    exact (within_dist e).mp (show Within ε x.val (project (0:Vec 0)).val
      from fun i => Fin.elim0 i)
  | succ r =>
    rw [Nat.succ_sub_one]
    apply finite_tables
    intro U h
    exact half_cover e U (fun P t w => a.pack_bound b P (fun _ z => h (t z)) w)

lemma volumeSlots_bound (r M : ℕ) (b : p < 1) :
    (1-p)*volumeSlots r M p ≤ (M:ℝ)*2^(r-1) := by
  unfold volumeSlots
  split
  next h =>
    rw [h,sub_zero,one_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  have z := sub_pos.mpr b
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' z).mp
    (Nat.floor_le (by positivity))) (by positivity)

end
end Channel.Fixed
