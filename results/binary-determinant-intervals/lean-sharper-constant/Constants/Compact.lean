import Constants.Generator

/-! Compact representatives modulo any nonsingular binary lattice. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
open Discrepancy
variable {H L : ℕ}

def Small (m H : ℕ) := 0 < m ∧ (m:ℝ)*log (2*(m:ℝ)) < 2*(H+1:ℝ)^2

lemma real_coeffs (A : Matrix X X ℤ) (nz : A.det ≠ 0) (y : X → ℤ) :
    ∃ α : X → ℝ, ∀ i, ∑ j, α j*(A i j:ℝ) = y i := by
  let U := A.map (Int.castRingHom ℝ)
  let α := U⁻¹ *ᵥ vec ℝ y
  have det : U.det = (A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have un : IsUnit U.det := isUnit_iff_ne_zero.mpr (det ▸ by exact_mod_cast nz)
  have ex : U *ᵥ α = vec ℝ y := by unfold α;rw [mulVec_mulVec,mul_nonsing_inv _ un,one_mulVec]
  refine ⟨α,fun i => ?_⟩
  rw [←show vec ℝ y i=(y i:ℝ) from rfl,←ex]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem short_coset (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (y : X → ℤ) (h : Small m H) :
    ∃ x : X → ℤ, ∀ i, |(y-translateRow Aᵀ x) i| ≤ (H:ℤ) := by
  cases isEmpty_or_nonempty X with
  | inl emp => exact ⟨0,fun j => isEmptyElim j⟩
  | inr ne =>
    obtain ⟨α,act⟩ := real_coeffs A nz y
    let B (i j : X) := (A i j:ℝ)
    have sq (i) : ∑ j, (B i j)^2 ≤ (m:ℝ) := by
      have u (j) : B i j ^ 2 ≤ 1 := by rcases b i j with v|v <;> simp [B,v]
      apply (sum_le_sum (s:=univ) (fun j _ => u j)).trans
      simpa using size
    have pay : (m:ℝ)*log (2*Fintype.card X:ℝ) < 2*(H+1:ℝ)^2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) (show (2*Fintype.card X:ℝ) ≤ 2*m by gcongr))
        (Nat.cast_nonneg _)) h.2
    have := h.1
    obtain ⟨w,good⟩ := simultaneous (by positivity) (by positivity) α B sq pay
    let x (i : X) := Discrepancy.choose (α i) (w i)
    refine ⟨x,fun i => ?_⟩
    have eq : Discrepancy.error α (B i) w = -(((y-translateRow Aᵀ x) i:ℤ):ℝ) := by
      rw [Pi.sub_apply,translate_entry,Int.cast_sub,Int.cast_sum,neg_sub,←act i,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [err,sub_mul,Int.cast_mul,transpose_apply]
    have e := good i
    rw [eq,abs_neg,←Int.cast_abs,←Int.cast_natCast,←Int.cast_one,←Int.cast_add] at e
    exact Int.le_of_lt_add_one (by exact_mod_cast e)

theorem one_column {D : ℕ} (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (big : (D:ℤ) ≤ |A.det|) (h : Small m H) (code : Codec H L) :
    Frame D (m+1+L) := by
  obtain ⟨y,hy⟩ := crt_lift nz
  obtain ⟨x,bx⟩ := short_coset size b nz y h
  let v := y-translateRow Aᵀ x
  let B := BD.start A (col1 v)
  have pr := start_prim (col1 v) ((hy.shift x).full nz df)
  let j : X ⊕ Unit := Sum.inr ()
  have e : topSet X Unit = univ.erase j := by
    ext (i|u) <;> simp [j]
  rw [e] at pr
  have dt : (D:ℤ) ≤ |cof B j j| := by
    have a : B j = pick j := start_bot (col1 v) _ (bot_right _)
    rw [cof,←a,updateRow_eq_self,start_det]
    exact big
  have label : Labeled B 0 (toll X L) := by
    rintro (i|u) (l|w) t
    · exact (t (b _ _)).elim
    · exact Or.inr ⟨H,code,bx i⟩
    · exact (t zero_bit).elim
    exact (t (binary_one u w)).elim
  apply pack_frame label (primitive_iff_completion.mp pr) dt
  simp [budget,toll,Fintype.sum_sum_type,size]

end
end BD.Optim
