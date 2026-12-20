import Proof.CubeTriangular
import Proof.Inner

/-! Simultaneous binary realization of the diagonal blocks. The
designated entries have a whole empty row of bits in that column group. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {k : ℕ} {E : Listing k} {A : ArraySq k X} {b : X}
    {G : Masks k → Matrix X X ℤ}

def capacity (S : Sets k) := 2^(S.card-1)

structure Template (E : Listing k) (G : Masks k → Matrix X X ℤ) (b : X)
    (A : ArraySq k X) : Prop where
  binary : Binary A
  clear : ∀ i, i ≠ 0 → ∀ j, A (i,b) (j,b) = 0
  above : ∀ i j, i < j → ∀ x y, coeff (E.e j) (line E A i x y) = 0
  same : ∀ i x y, coeff (E.e i) (line E A i x y) = G i x y

lemma bit_functions (E : Listing k) (G : Masks k → Matrix X X ℤ)
    (base : G 0 = 1) (bound : ∀ i, i ≠ 0 → ∀ a c, |G i a c| ≤ capacity (E.e i))
    (i : Masks k) (a c : X) :
    ∃ f : Sets k → ℤ, (∀ U, Bit (f U)) ∧ (G i a c = 0 → ∀ U, f U = 0) ∧
      coeff (E.e i) f = G i a c ∧ ∀ T, ¬T ⊆ E.e i → coeff T f = 0 := by
  by_cases z : i = 0
  · subst i
    refine ⟨fun _ => G 0 a c,fun _ => by rw [base]; exact binary_one _ _,fun h _ => h,?_,?_⟩
    · simp [E.first,coeff,parity]
    intro T h
    exact cancel_outside h (fun _ => G 0 a c)
  exact choose_value (E.nonempty z) _ (by simpa [capacity] using bound i z a c)

theorem realize (E : Listing k) (G : Masks k → Matrix X X ℤ) (b : X)
    (base : G 0 = 1) (bound : ∀ i, i ≠ 0 → ∀ a c, |G i a c| ≤ capacity (E.e i))
    (clear : ∀ i, i ≠ 0 → G i b b = 0) :
    ∃ A, Template E G b A := by
  choose f bit off own outside using bit_functions E G base bound
  let A : ArraySq k X := of fun x y => f x.1 x.2 y.2 (E.e y.1)
  have view (i x y) : line E A i x y = f i x y := by
    funext U
    simp [line,A]
  refine ⟨A,fun _ _ => bit _ _ _ _,fun i h j => off _ _ _ (clear i h) _,?_,?_⟩
  · intro i j lt x y
    rw [view]
    exact outside i x y _ (fun h => lt.not_ge (E.sorted h))
  intro i x y
  rw [view]
  exact own i x y

def wire (E : Listing k) (b : X) (i : Masks k) (y : Masks k × X) : ℤ :=
  if y.2 = b then monomial (E.e i) (E.e y.1) else 0

lemma wire_bit (E : Listing k) (b : X) (i : Masks k) (y : Masks k × X) :
    Bit (wire E b i y) := by
  unfold wire monomial
  split_ifs <;> first | exact zero_bit | exact one_bit

lemma wire_coeff (E : Listing k) (b : X) (i j : Masks k) (c : X) :
    coeff (E.e j) (fun U => wire E b i (E.e.symm U,c)) =
      if i = j then pick b c else 0 := by
  by_cases h : c = b
  · subst c
    simp [wire,monomial_coeff,pick,E.e.injective.eq_iff]
  simp [wire,h,coeff,pick]

lemma wire_last (E : Listing k) (b : X) :
    wire E b (prev (2^k) 0) = pick (prev (2^k) 0,b) := by
  funext ⟨i,a⟩
  have eq : E.e (prev (2^k) 0) ⊆ E.e i ↔ i = prev (2^k) 0 := by
    exact ⟨fun h => le_antisymm (prev_top i) (E.sorted h),by rintro rfl; exact Subset.refl _⟩
  simp only [wire,monomial,eq,pick,Pi.single_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

end
end BD.Cube
