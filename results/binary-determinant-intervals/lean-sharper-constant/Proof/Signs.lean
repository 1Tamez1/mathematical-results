import Proof.GramBound

/-! Exact conversion of sign determinants to binary determinants by
normalization, with no hypothesis of nonsingularity. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def signOf {n : ℕ} (a : Fin n → Fin n → Bool) : Square n :=
  of fun i j => if a i j then 1 else -1

def signMax (n : ℕ) := univ.sup (fun a : Fin n → Fin n → Bool => (signOf a).det.natAbs)

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

theorem sign_maximizer (n : ℕ) : ∃ A : Square n, Sign A ∧ A.det.natAbs = signMax n := by
  obtain ⟨a,_,h⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun a : Fin n → Fin n → Bool => (signOf a).det.natAbs)
  refine ⟨signOf a,?_,h.symm⟩
  intro i j
  simp only [signOf,of_apply]
  split <;> simp

lemma le_signMax {A : Square n} (s : Sign A) : A.det.natAbs ≤ signMax n := by
  let a := fun i j => decide (A i j = 1)
  have e : A = signOf a := by
    ext i j
    rcases s i j with u|u <;> simp [signOf,a,u]
  rw [e]
  exact le_sup (f:=fun a => (signOf a).det.natAbs) (mem_univ _)

lemma sign_transport {A : Matrix X X ℤ} (s : Sign A) (size : Fintype.card X = n) :
    A.det.natAbs ≤ signMax n := by
  let e := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card (Fin n) by simp [size])
  have b : Sign (reindex e e A) := fun _ _ => s _ _
  simpa only [det_reindex_self] using le_signMax b

def toSigns (A : Square n) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℤ :=
  fromBlocks 1 (of fun _ _ => 1) (of fun _ _ => 1) (of fun i j => 1-2*A i j)

lemma toSigns_sign {A : Square n} (b : Binary A) : Sign (toSigns A) := by
  rintro (i|i) (j|j)
  · simp [toSigns]
  · exact Or.inl rfl
  · exact Or.inl rfl
  rcases b i j with h|h <;> norm_num [toSigns,h]

lemma toSigns_det (A : Square n) : (toSigns A).det.natAbs = 2^n * A.det.natAbs := by
  have eq : (of fun i j => 1-2*A i j) -
      (of fun (_ : Fin n) (_ : Unit) => (1:ℤ)) * (of fun (_ : Unit) (_ : Fin n) => (1:ℤ)) =
      (-2:ℤ) • A := by
    ext i j
    simp [mul_apply]
  unfold toSigns
  rw [det_fromBlocks_one₁₁,eq,det_smul,Fintype.card_fin,Int.natAbs_mul,Int.natAbs_pow]
  rfl

lemma sign_diag {u : X → ℤ} (h : ∀ i, u i = 1 ∨ u i = -1) :
    (diagonal u).det.natAbs = 1 := by
  rw [← Int.natCast_inj,Int.natCast_natAbs,det_diagonal,Finset.abs_prod]
  simp only [Nat.cast_one]
  exact prod_eq_one fun i _ => by rcases h i with v|v <;> simp [v]

lemma normalize_signs {A : Matrix X X ℤ} (s : Sign A) (z : X) :
    ∃ B : Matrix X X ℤ, Sign B ∧ B.det.natAbs = A.det.natAbs ∧
      (∀ j, B z j = 1) ∧ ∀ i, B i z = 1 := by
  let u := fun i => A i z
  let v := fun j => A z z * A z j
  let B := diagonal u * A * diagonal v
  have hb (i j : X) : B i j = u i * A i j * v j := by simp [B]
  have hu (i : X) : u i = 1 ∨ u i = -1 := s i z
  have hv (j : X) : v j = 1 ∨ v j = -1 := sign_mul (s z z) (s z j)
  refine ⟨B,fun i j => by rw [hb]; exact sign_mul (sign_mul (hu i) (s i j)) (hv j),
    ?_,?_,?_⟩
  · simp only [B,det_mul,Int.natAbs_mul,sign_diag hu,sign_diag hv,one_mul,mul_one]
  · intro j
    rw [hb]
    exact sign_sq (hv j)
  intro i
  rw [hb]
  unfold u v
  rw [sign_sq (s i z),sign_sq (s z z),one_mul]

lemma fromSigns {A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℤ} (s : Sign A) :
    ∃ B : Square n, Binary B ∧ A.det.natAbs = 2^n * B.det.natAbs := by
  obtain ⟨C,c,d,r,l⟩ := normalize_signs s (Sum.inl ())
  let B : Square n := of fun i j => if C (.inr i) (.inr j) = 1 then 0 else 1
  have e : C = toSigns B := by
    ext (i|i) (j|j)
    · simpa [toSigns] using r (.inl j)
    · exact r _
    · exact l _
    rcases c (.inr i) (.inr j) with x|x <;> norm_num [toSigns,B,x]
  refine ⟨B,?_,d.symm.trans (by rw [e,toSigns_det])⟩
  intro i j
  simp only [B,of_apply]
  split <;> first | exact zero_bit | exact one_bit

theorem sign_binary (n : ℕ) : signMax (n+1) = 2^n * M n := by
  apply le_antisymm
  · obtain ⟨A,s,m⟩ := sign_maximizer (n+1)
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin (n+1)) =
      Fintype.card (Unit ⊕ Fin n) by simp [add_comm])
    obtain ⟨B,b,v⟩ := fromSigns (A:=reindex e e A) (fun _ _ => s _ _)
    rw [det_reindex_self,m] at v
    rw [v]
    exact Nat.mul_le_mul_left _ (le_M b)
  obtain ⟨A,b,m⟩ := maximizer n
  have v := sign_transport (n:=n+1) (toSigns_sign b) (by simp [add_comm])
  rwa [toSigns_det,m] at v

theorem signMax_pos (hn : 0 < n) : 0 < signMax n := by
  cases n with
  | zero => omega
  | succ n => rw [sign_binary]; exact Nat.mul_pos (by positivity) (one_le_M n)

end
end BD
