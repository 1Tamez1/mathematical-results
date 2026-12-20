import Constants.Robust

/-! A pivot bound for sums of independent bits and a swap of a
whole set of coordinates. These estimates work over any field. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d : ℕ}

lemma digit_difference (w : Fin a → Bool) (i : Fin a) :
    digit (Function.update w i true) - digit (Function.update w i false) = 1 := by
  unfold digit
  rw [sub_sub_sub_cancel_right,←sum_sub_distrib,sum_eq_single i]
  · simp [token]
  · intro j _ ne; rw [Function.update_of_ne ne,Function.update_of_ne ne,sub_self]
  simp

lemma signal_delta (w : Seeds X a) (i : X) (x y : Fin a → Bool) :
    vec K (signal (Function.update w i x)) - vec K (signal (Function.update w i y)) =
      (↑(digit x-digit y:ℤ):K) • axis K i := by
  ext j
  by_cases e : j = i <;> simp [e,vec,signal,axis]

theorem signal_pivots (V : Submodule K (X → K)) (ha : 0 < a) (d : ℕ)
    (room : finrank K V + d ≤ Fintype.card X) :
    pr (fun w : Seeds X a => vec K (signal w) ∈ V) ≤ (1/2:ℝ)^d := by
  induction d generalizing V with
  | zero => rw [pow_zero]; exact pr_le _
  | succ d ih =>
    obtain ⟨i,hi⟩ := outside_exists V (by omega)
    let W := grow V (axis K i)
    have e : finrank K W + d ≤ Fintype.card X := by
      unfold W; rw [rank_grow hi]; omega
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih W e) (by norm_num))
    apply pr_cut i
    · intro w x hx
      have hh := signal_delta (K:=K) w i (w i) x
      rw [Function.update_eq_self] at hh
      have hv : vec K (signal w) - vec K (signal (Function.update w i x)) ∈ W := by
        rw [hh]; exact W.smul_mem _ (mem_grow _ _)
      exact (W.sub_mem_iff_left (le_grow _ _ hx)).mp hv
    intro w _
    let j : Fin a := ⟨0,ha⟩
    rw [pr_resample j]
    apply expect_le univ_nonempty
    intro x _
    let P (b : Bool) := vec K (signal (Function.update w i (Function.update x j b))) ∈ V
    have no : P true → ¬P false := by
      intro t f
      have g := V.sub_mem t f
      rw [signal_delta,digit_difference,Int.cast_one,one_smul] at g
      contradiction
    change pr P ≤ _
    unfold pr
    rw [avg_bool]
    by_cases h : P true
    · rw [flag_not _ (no h)]; linarith [flag_le (P true)]
    rw [flag_not _ h]; linarith [flag_le (P false)]

def stitch {Ω : Type} (P : Finset X) (u v : X → Ω) : X → Ω :=
  fun i => if i ∈ P then u i else v i

theorem pr_stitch {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Finset X) (g : (X → Ω) → Prop) :
    pr g = 𝔼 w, pr (fun x => g (stitch P w x)) := by
  let T (u : (X → Ω) × (X → Ω)) := (stitch P u.1 u.2,stitch P u.2 u.1)
  have inv : Function.Involutive T := by
    intro z; ext i <;> by_cases e : i ∈ P <;> simp [T,stitch,e]
  let e : (X → Ω) × (X → Ω) ≃ (X → Ω) × (X → Ω) := ⟨T,T,inv,inv⟩
  have t := Fintype.expect_equiv e (fun z => flag (g (stitch P z.1 z.2)))
    (fun z => flag (g z.1)) (fun _ => rfl)
  rw [avg_prod,avg_prod] at t
  simpa only [Fintype.expect_const] using t.symm

lemma stitch_delta (P : Finset X) (u v : Seeds X a) :
    vec K (signal v) - vec K (signal (stitch P u v)) ∈ axes K P := by
  apply axes_of_support
  intro i hi
  by_contra x
  exact (mem_filter.mp hi).2 (by simp [signal,vec,stitch,x])

lemma adaptive_pivots (P S : Finset X) (A : Matrix X X ℤ) (ha : 0 < a)
    (g : Seeds X a → Place) (seen : ∀ u v, g (stitch P u v) = g u)
    (size : P.card + S.card + d ≤ Fintype.card X) :
    pr (fun w => vec (FieldAt (g w)) (signal w) ∈ rows (FieldAt (g w)) A S) ≤ (1/2:ℝ)^d := by
  rw [pr_stitch P]
  apply expect_le univ_nonempty
  intro u _
  let F := FieldAt (g u)
  let W := axes F P ⊔ rows F A S
  have room : finrank F W + d ≤ Fintype.card X := by
    apply le_trans _ size
    apply Nat.add_le_add_right
    apply le_trans (rank_sup_le _ _)
    rw [axes_rank]
    exact Nat.add_le_add_left (rows_rank_le _ _) _
  apply le_trans _ (signal_pivots W ha d room)
  apply pr_mono
  intro v hv
  rw [seen] at hv
  exact (W.sub_mem_iff_left (show vec F (signal (stitch P u v)) ∈ W from
    (show rows F A S ≤ W from le_sup_right) hv)).mp
    ((show axes F P ≤ W from le_sup_left) (stitch_delta P u v))

end
end BD.Optim
