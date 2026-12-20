import Constants.Reverse

/-! A nonzero leading digit and alternating signs. This is the
negative-base counterpart of Presentation.Horner. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n k D H : ℕ} {X Y Z : Type} {q : Fin n → ℕ}

def product (q : Fin n → ℕ) := ∏ i, (q i+1)

theorem alternating (q : Fin n → ℕ) (bound : ∀ i, q i ≤ H)
    (hd : D < (H+1)*product q) {e : ℤ} (he : |e|=1) :
    ∃ x d : Fin (n+1) → ℤ, x 0 = d 0 ∧ x (Fin.last n) = e*D ∧
      (∀ j, |d j| ≤ (H:ℤ)) ∧ ∀ i : Fin n, x i.succ + ((q i:ℤ)+1)*x i.castSucc = d i.succ := by
  induction n generalizing D e with
  | zero =>
    have sm : D ≤ H := by simpa [product,Nat.lt_succ_iff] using hd
    exact ⟨fun _ => e*D,fun _ => e*D,rfl,rfl,fun _ => by
      rw [abs_mul,he,one_mul,Int.abs_natCast];exact_mod_cast sm,fun i => Fin.elim0 i⟩
  | succ n ih =>
    let t := q (Fin.last n) + 1
    have pt : 0 < t := Nat.succ_pos _
    rw [product,Fin.prod_univ_castSucc,←mul_assoc] at hd
    obtain ⟨x,d,z,v,a,r⟩ := ih (fun i => q i.castSucc) (fun i => bound _)
      ((Nat.div_lt_iff_lt_mul pt).mpr hd) (e:=-e) (by rwa [abs_neg])
    let snoc (a : Fin (n+1) → ℤ) (b : ℤ) := Fin.snoc (α:=fun _ => ℤ) a b
    have sn (a : Fin (n+1) → ℤ) (b : ℤ) (i : Fin (n+1)) :
        snoc a b i.castSucc = a i := Fin.snoc_castSucc _ _ _
    have endv (a : Fin (n+1) → ℤ) (b : ℤ) :
        snoc a b (Fin.last (n+1)) = b := Fin.snoc_last _ _
    refine ⟨snoc x (e*D),snoc d (e*(D%t:ℕ)),?_,endv _ _,?_,?_⟩
    · exact (sn _ _ 0).trans (z.trans (sn _ _ 0).symm)
    · intro j
      induction j using Fin.lastCases with
      | last =>
        rw [endv,abs_mul,he,one_mul,Int.abs_natCast]
        exact_mod_cast le_trans (Nat.le_of_lt_succ (Nat.mod_lt D pt)) (bound _)
      | cast j => rw [sn];exact a j
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,endv,endv,sn,v]
      have eq : (t:ℤ)*↑(D/t:ℕ)+↑(D%t:ℕ) = D := by exact_mod_cast Nat.div_add_mod D t
      have u : (q (Fin.last n):ℤ)+1 = t := by simp [t]
      rw [u]
      linarith only [congrArg (fun x : ℤ => e*x) eq]
    | cast i =>
      rw [← Fin.castSucc_succ,sn,sn,sn]
      exact r i

def subdiag (n : ℕ) := carry (fun _ : Fin n => 1)
def bidiag (q : Fin n → ℕ) := (1:Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + carry (fun i => q i+1)

lemma sub_bits (n : ℕ) : Binary ((1:Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + subdiag n) := by
  intro i j
  induction i using Fin.cases with
  | zero =>
    rw [add_apply,subdiag,first,add_zero]
    exact binary_one _ _
  | succ i =>
    rw [add_apply,subdiag,later]
    split
    next h =>
      subst j
      rw [one_apply,if_neg (Fin.castSucc_lt_succ i).ne',zero_add]
      exact one_bit
    rw [add_zero];exact binary_one _ _

lemma bidiag_det (q : Fin n → ℕ) : (bidiag q).det = 1 := by
  let r := fun i => q i+1
  have t {i j : Fin (n+1)} (h : i ≤ j) : carry r i j = 0 := by
    induction i using Fin.cases with
    | zero => exact first _ _
    | succ i =>
      rw [later,if_neg]
      intro e
      subst j
      exact (Fin.castSucc_lt_succ i).not_ge h
  have b : ((1:Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + carry r).BlockTriangular OrderDual.toDual := by
    intro i j h
    change i < j at h
    rw [add_apply,t h.le,one_apply,if_neg h.ne,add_zero]
  rw [bidiag,det_of_lowerTriangular _ b]
  exact prod_eq_one (fun i _ => by rw [add_apply,t le_rfl,one_apply_eq,add_zero])

lemma bidiag_run (q : Fin n → ℕ) (x d : Fin (n+1) → ℤ) (z : x 0 = d 0)
    (r : ∀ i : Fin n, x i.succ + ((q i:ℤ)+1)*x i.castSucc = d i.succ) :
    bidiag q *ᵥ x = d := by
  rw [bidiag,add_mulVec,one_mulVec]
  ext i
  induction i using Fin.cases with
  | zero => simp [mulVec,dotProduct,first,z]
  | succ i => simpa [mulVec,dotProduct,later] using r i

end
end BD.Optim.Radix
