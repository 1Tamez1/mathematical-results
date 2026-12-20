import Constants.Reduce

/-! Conditional on all entries except the two corners, the residual
codimension is at least two minus the old defect. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {T : ℕ} [NeZero T]

def topSpan (K : Type) [Field K] (A : Matrix X X ℤ) (C : Matrix X Bool ℤ) :=
  rows K (BD.start A C) (topSet X Bool)

lemma top_wide (A : Matrix X X ℤ) (C : Matrix X Bool ℤ) :
    topSpan K A C = rspace K (wide A C) := by
  have e (i : X) : BD.start A C (Sum.inl i) = wide A C i := by ext (j|j) <;> rfl
  apply le_antisymm <;> apply rows_le.mpr
  · rintro (i|i) hi
    · rw [e]; exact row_in _ _ _
    exact (top_right _ hi).elim
  intro i _
  rw [←e];exact mem_rows (top_left i)

lemma corner_width (A : Matrix X X ℤ) (C : Matrix X Bool ℤ) (p : Nat.Primes) :
    Fintype.card X + 2 ≤ finrank (PF p)
      (topSpan (PF p) A C ⊔ axes (PF p) (botSet X Bool) : Submodule _ _) + defect A p := by
  let F := PF p
  let V := topSpan F A C
  let U := axes F (botSet X Bool)
  let W := V ⊔ U
  let L : (X ⊕ Bool → F) →ₗ[F] (X → F) := LinearMap.funLeft F F Sum.inl
  let R := L.domRestrict W
  have ker : U ≤ LinearMap.ker L := by
    apply rows_le.mpr
    rintro (i|i) hi
    · exact (bot_left _ hi).elim
    rw [vec_pick,LinearMap.mem_ker]
    ext j; simp [L,axis]
  let g : U →ₗ[F] LinearMap.ker R :=
    LinearMap.codRestrict _ (Submodule.inclusion (show U ≤ W from le_sup_right))
      (fun z => show L z.val = 0 from ker z.property)
  have eg : Function.Injective g := fun x y h =>
    Subtype.ext (congrArg (fun u : LinearMap.ker R => u.val.val) h)
  have size := LinearMap.finrank_le_finrank_of_injective eg
  have rg : rspace F A ≤ LinearMap.range R := by
    apply rows_le.mpr
    intro i _
    have hi : vec F (wide A C i) ∈ V := by unfold V;rw [top_wide];exact row_in _ _ _
    exact ⟨⟨_,(show V ≤ W from le_sup_left) hi⟩,rfl⟩
  have ub := finrank_mono rg
  rw [rdim] at ub
  have z : finrank F U = 2 := by rw [show U = axes F (botSet X Bool) from rfl,axes_rank,bot_size];rfl
  have rn := R.finrank_range_add_finrank_ker
  change _ ≤ finrank F W + (Fintype.card X - (over F A).rank)
  omega

def corners (x : X → ℤ) (w : Bool → Fin T) : X ⊕ Bool → ℤ := Sum.elim x (unpack w)

lemma corner_change (x : X → ℤ) (w : Bool → Fin T) (i : Bool) (a b : Fin T) :
    corners x (Function.update w i a) - corners x (Function.update w i b) =
      Pi.single (Sum.inr i) ((a.val:ℤ)-b.val) := by
  ext (j|j)
  · simp [corners]
  by_cases e : j = i <;> simp [corners,unpack,e,Pi.single_apply]

lemma corner_delta (x : X → ℤ) (w : Bool → Fin T) (i : Bool) (a b : Fin T) (p : Nat.Primes) :
    vec (PF p) (corners x (Function.update w i a)) - vec (PF p) (corners x (Function.update w i b)) =
      ((a.val:PF p)-b.val) • axis (PF p) (Sum.inr i) := by
  rw [← vec_sub,corner_change,vec_single,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem corner_pivots (x : X → ℤ) (p : Nat.Primes)
    (V : Submodule (PF p) (X ⊕ Bool → PF p)) (d : ℕ)
    (h : finrank (PF p) V + d ≤
      finrank (PF p) (V ⊔ axes (PF p) (botSet X Bool) : Submodule _ _)) :
    pr (fun w : Bool → Fin T => vec (PF p) (corners x w) ∈ V) ≤ (atom T p)^d := by
  induction d generalizing V with
  | zero => rw [pow_zero];exact pr_le _
  | succ d ih =>
    let U := axes (PF p) (botSet X Bool)
    have out : ∃ i : Bool, axis (PF p) (Sum.inr i) ∉ V := by
      by_contra! no
      have sub : U ≤ V := by
        apply rows_le.mpr
        rintro (i|i) hi
        · exact (bot_left _ hi).elim
        rw [vec_pick]; exact no _
      rw [sup_eq_left.mpr sub] at h;omega
    obtain ⟨i,hi⟩ := out
    let W := grow V (axis (PF p) (Sum.inr i))
    have step : finrank (PF p) W + d ≤ finrank (PF p) (W ⊔ U : Submodule _ _) := by
      apply le_trans _ (finrank_mono (sup_le_sup (show V ≤ W from le_grow _ _) (le_refl U)))
      unfold W U; rw [rank_grow hi];omega
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih W step) (atom_nn _ _))
    apply pr_cut i
    · intro w a hx
      have hh := corner_delta x w i (w i) a p
      rw [Function.update_eq_self] at hh
      have hv : vec (PF p) (corners x w) - vec (PF p) (corners x (Function.update w i a)) ∈ W := by
        rw [hh]; exact W.smul_mem _ (mem_grow _ _)
      exact (W.sub_mem_iff_left (le_grow _ _ hx)).mp hv
    intro w _
    apply pr_residue p
    intro a b ha hb
    have ht := V.sub_mem ha hb
    rw [corner_delta] at ht
    by_contra hn
    exact hi ((V.smul_mem_iff (sub_ne_zero.mpr hn)).mp ht)

lemma fixed_corners (x : X → ℤ) (A : Matrix X X ℤ) (C : Matrix X Bool ℤ)
    (p : Nat.Primes) (h : defect A p + d ≤ 2) :
    pr (fun w : Bool → Fin T => vec (PF p) (corners x w) ∈ topSpan (PF p) A C)
      ≤ (atom T p)^d := by
  apply corner_pivots
  have sm : finrank (PF p) (topSpan (PF p) A C) ≤ Fintype.card X :=
    (rows_rank_le _ _).trans (top_size.le)
  have := corner_width A C p
  omega

lemma extend_cost {Ω : Type} [Fintype Ω] (x : Ω → X → ℤ)
    (A : Matrix X X ℤ) (C : Matrix X Bool ℤ) (p : Nat.Primes) (h : defect A p + d ≤ 2) :
    pr (fun z : Ω × (Bool → Fin T) => vec (PF p) (corners (x z.1) z.2) ∈ topSpan (PF p) A C)
      ≤ atom T p ^ d * pr (fun v => vec (PF p) (x v) ∈ rspace (PF p) A) := by
  rw [pr,avg_prod,pr,mul_expect]
  apply expect_le_expect
  intro v _
  change pr (fun w : Bool → Fin T => vec (PF p) (corners (x v) w) ∈ topSpan (PF p) A C)
    ≤ _ 
  by_cases e : vec (PF p) (x v) ∈ rspace (PF p) A
  · rw [flag_of _ e,mul_one]; exact fixed_corners (T:=T) (x v) A C p h
  rw [flag_not _ e,mul_zero]
  apply le_of_eq
  apply pr_false
  intro w
  rw [top_wide]
  exact outside_wide (C:=C) (v:=unpack w) A (x v) e

end
end BD.Optim
