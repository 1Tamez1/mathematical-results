import Constants.TaxPay
import Constants.Scalar

/-! A single small inverse entry scales a whole short column.
The only remaining charges are the two fixed-height digit columns. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}

variable {u v : X → ℤ} {D : ℕ}

lemma small_digits : Codec 131072 22 :=
  (growth8 (by decide) (growth8 (by decide) stage6)).weaken (by decide)

theorem interchange (b : Binary A) (nz : A.det ≠ 0) (df : deficiency A 1)
    (esc : Avoids A (fused H u v)) (scale : Entry k H)
    (bu : ∀ i, |u i| ≤ 131072) (bv : ∀ i, |v i| ≤ 131072) (big : (D:ℤ) ≤ |A.det|) :
    Frame D (Fintype.card X+45+k) := by
  let y := fused H u v
  let F := BD.start A (col1 y)
  let c : X ⊕ Unit := Sum.inr ()
  have prim : PrimitiveAt F c := by
    apply primitive_iff_completion.mp
    have e : topSet X Unit = univ.erase c := by ext (i|i) <;> simp [c]
    rw [←e];exact start_prim (col1 y) (esc.full nz df)
  have size : (D:ℤ) ≤ |cof F c c| := by
    have a : F c = pick c := start_bot (col1 y) _ (bot_right _)
    rw [cof,←a,updateRow_eq_self,start_det]
    exact big
  obtain ⟨B,s,j,bb,db,e,_⟩ := scale
  let W : Matrix (X ⊕ Unit) (Fin k) ℤ :=
    of (fun i l => if l=j then rim (-v) 0 i else 0)
  let N := BD.start A (col1 u)
  let M := fromBlocks B (injectAt s c) W N
  have cut : N-W*(B⁻¹*injectAt s c) = F := by
    have eval (i l) :
        (W*(B⁻¹*injectAt s c)) i l = if l=c then (rim (-v) 0 i)*(H:ℤ) else 0 := by
      by_cases h : l=c
      · simp [mul_apply,W,h,injectAt,pick,Pi.single_apply,e]
      simp [mul_apply,W,h,injectAt,pick,Pi.single_apply]
    ext (i|i) (l|l) <;> simp [sub_apply,eval,N,F,BD.start,c,rim,col1,y,fused,smul_eq_mul] <;> ring
  have tr : Transport F M Sum.inr := transport_recover _ _ _ _ db cut
  let price : Fin k ⊕ (X ⊕ Unit) → ℕ :=
    Sum.elim (fun a => if a=j then 22 else 0) (toll X 22)
  have label : Labeled M 0 price := by
    rintro (a|a) (l|l) no
    · exact (no (bb _ _)).elim
    · exact (no (inject_bits s c _ _)).elim
    · by_cases eq : l=j
      · subst l;right
        have cost : price (.inl j) = 22 := by simp [price]
        rw [cost]
        refine ⟨131072,small_digits,?_⟩
        cases a with
        | inl a => simpa [M,W,rim] using bv a
        | inr a => simp [M,W,rim]
      exact (no (by simp [M,W,Bit,eq])).elim
    cases a with
    | inr a =>
      cases l with
      | inl l => exact (no zero_bit).elim
      | inr l => exact (no (binary_one a l)).elim
    | inl a =>
      cases l with
      | inl l => exact (no (b _ _)).elim
      | inr l => exact Or.inr ⟨131072,small_digits,bu _⟩
  apply pack_frame (j:=Sum.inr c) label (tr.primitive prim) (by rwa [tr.cofactor])
  simp [price,toll,budget,Fintype.sum_sum_type]
  <;> omega

theorem assemble (hn : 10^6 ≤ n) (s : Fast.Sound A n 1)
    (size : 20*Fintype.card X ≤ 21*n) (price : ∑ p ∈ divisors A.det, invp p ≤ 0.975)
    (scale : Entry k (radius n)) (big : (D:ℤ) ≤ |A.det|) :
    Frame D (Fintype.card X+45+k) := by
  obtain ⟨w,esc⟩ := escapes hn s size price
  exact interchange s.binary s.nz s.defic esc scale
    (fun i => digit_limits (w.1 i)) (fun i => digit_limits (w.2 i)) big

end
end BD.Optim.Duplex
