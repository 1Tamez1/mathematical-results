import Proof.Extensions

/-! Removing zeros and changing column signs preserve the precise
description of a one-generator kernel after any change of scalars. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

/-- Each column consists of zeros and one fixed sign. The generator is
strictly positive over the integers and has a unit coordinate. -/
def PositiveSystem (q bound : ℕ) :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (A : Matrix Y X ℤ) (m : X → ℤ) (s : X),
    Fintype.card X ≤ bound ∧ Fintype.card Y < bound ∧
    (∀ i, 0 < m i) ∧ m s = 1 ∧ (∑ i, m i) = (q:ℤ) ∧
    (∀ j, (∀ i, Bit (A i j)) ∨ (∀ i, Bit (-A i j))) ∧
    ∀ (R : Type) [CommRing R] (z : X → R),
       A.map (Int.castRingHom R) *ᵥ z = 0 ↔ z = z s • (fun j => (m j:R))

variable {X : Type} {v : X → ℤ} {s : X} {R : Type} [CommRing R]

def direction (x : ℤ) : ℤ := if x < 0 then -1 else 1

lemma direction_abs (x : ℤ) : direction x * |x| = x := by
  by_cases hn : x < 0
  · simp [direction,hn,abs_of_neg hn]
  simp [direction,hn,abs_of_nonneg (not_lt.mp hn)]

lemma direction_shift (x : ℤ) (u w : R) :
    (direction x:R)*u = w*(x:R) ↔ u = w*((|x|:ℤ):R) := by
  by_cases hn : x < 0
  · simp [direction,hn,abs_of_neg hn,neg_eq_iff_eq_neg]
  simp [direction,hn,abs_of_nonneg (not_lt.mp hn)]

abbrev Support (v : X → ℤ) := {i : X // v i ≠ 0}

def liftSigned (v : X → ℤ) (z : Support v → R) (i : X) :=
  if h : v i ≠ 0 then (direction (v i):R) * z ⟨i,h⟩ else 0

def restricted (A : Matrix X X ℤ) (v : X → ℤ) (s : X) :
    Matrix {i // i ≠ s} (Support v) ℤ :=
  of fun i j => A i.val j.val * direction (v j.val)

lemma lift_iff (z : Support v → R) (a : R) :
    liftSigned v z = a • (fun i => (v i : R)) ↔
      z = a • (fun i => ((|v i.val|:ℤ):R)) := by
  constructor
  · intro h
    ext i
    apply (direction_shift (v i.val) (z i) a).mp
    simpa [liftSigned,i.property] using congrFun h i.val
  rintro rfl
  ext i
  by_cases hv : v i ≠ 0
  · simp only [liftSigned,dif_pos hv,Pi.smul_apply,smul_eq_mul]
    exact (direction_shift _ _ _).mpr rfl
  simp [liftSigned,not_ne_iff.mp hv]

lemma restricted_bits {A : Matrix X X ℤ} (b : Binary A) (v : X → ℤ) (s : X) (j : Support v) :
    (∀ i, Bit (restricted A v s i j)) ∨ (∀ i, Bit (-restricted A v s i j)) := by
  by_cases h : v j.val < 0
  · right
    intro i
    simpa [restricted,direction,h] using b i.val j.val
  left
  intro i
  simpa [restricted,direction,h] using b i.val j.val

variable [Fintype X]

lemma support_sum {T : Type} [AddCommMonoid T] (f : X → T)
    (hf : ∀ i, v i = 0 → f i = 0) :
    (∑ i : Support v, f i.val) = ∑ i, f i := by
  have t := Fintype.sum_subtype_add_sum_subtype (fun i => v i ≠ 0) f
  have z : ∑ i : {i // ¬ v i ≠ 0}, f i.val = 0 :=
    sum_eq_zero fun i _ => hf _ (not_ne_iff.mp i.property)
  rw [z,add_zero] at t
  exact t

variable [DecidableEq X]

omit [DecidableEq X] in
lemma restricted_iff (A : Matrix X X ℤ) (s : X) (z : Support v → R) :
    (restricted A v s).map (Int.castRingHom R) *ᵥ z = 0 ↔
      ∀ i ≠ s, (A.map (Int.castRingHom R) *ᵥ liftSigned v z) i = 0 := by
  have eq (i : {i // i ≠ s}) :
      ((restricted A v s).map (Int.castRingHom R) *ᵥ z) i =
        (A.map (Int.castRingHom R) *ᵥ liftSigned v z) i.val := by
    simp only [mulVec,dotProduct]
    rw [← support_sum (v:=v) (f:=fun j => A.map (Int.castRingHom R) i.val j * liftSigned v z j)
      (by intro j e; simp [liftSigned,e])]
    apply sum_congr rfl
    intro j _
    simp [restricted,liftSigned,j.property,mul_assoc]
  constructor
  · intro e i h
    exact (eq ⟨i,h⟩).symm.trans (congrFun e _)
  intro e
  ext i
  exact (eq i).trans (e i.val i.property)

lemma kernel_over {A : Matrix X X ℤ} (d : A.det = 1) (r : A s = pick s)
    (w : A *ᵥ v = pick s) (z : X → R) :
    (∀ i ≠ s, (A.map (Int.castRingHom R) *ᵥ z) i = 0) ↔ z = z s • (fun j => (v j:R)) := by
  let f := Int.castRingHom R
  let B := A.map f
  have e : B *ᵥ (fun j => (v j:R)) = Pi.single s 1 := by
    ext i
    change (A.map f *ᵥ f ∘ v) i = _
    rw [← f.map_mulVec,w]
    by_cases q : i=s
    · subst i; simp [pick]
    simp [q,pick]
  have src : B s = Pi.single s 1 := by
    ext j
    by_cases q : j=s
    · subst j; simp [B,r,pick]
    simp [B,r,pick,q]
  have unit : IsUnit B.det := by
    have t : f A.det = B.det := f.map_det _
    rw [← t,d,map_one]; exact isUnit_one
  constructor
  · intro h
    have hz : B *ᵥ z = z s • (Pi.single s (1:R) : X → R) := by
      ext i
      by_cases q : i=s
      · subst i
        change B s ⬝ᵥ z = _
        simp [src]
      change (A.map (Int.castRingHom R) *ᵥ z) i = _
      rw [h i q]; simp [q]
    have he : B *ᵥ z = B *ᵥ (z s • fun j => (v j:R)) := by rw [hz,mulVec_smul,e]
    have u := congrArg (fun y => B⁻¹ *ᵥ y) he
    simpa only [mulVec_mulVec,B.nonsing_inv_mul unit,one_mulVec] using u
  intro hz i hi
  change (B *ᵥ z) i = 0
  rw [hz,mulVec_smul,e]
  simp [hi]

theorem Rooted.positive (h : Rooted v s) {q n : ℕ} (size : Fintype.card X ≤ n)
    (total : mass v = q) : PositiveSystem q n := by
  have u := h.unit
  obtain ⟨A,b,d,r,w⟩ := h
  let a : Support v := ⟨s,by simp [u]⟩
  refine ⟨Support v,{i // i ≠ s},inferInstance,inferInstance,restricted A v s,
    fun j => |v j.val|,a,(Fintype.card_subtype_le _).trans size,?_,?_,?_,?_,restricted_bits b v s,?_⟩
  · exact lt_of_lt_of_le (Fintype.card_subtype_lt (x:=s) (by simp)) size
  · exact fun i => abs_pos.mpr i.property
  · simp [a,u]
  · exact (support_sum (v:=v) (fun i => |v i|) (by intro i e; simp [e])).trans total
  intro R inst z
  have sv : liftSigned v z s = z a := by
    have nz : v s ≠ 0 := by simp [u]
    simp only [liftSigned,dif_pos nz]
    change (direction (v s):R) * z a = z a
    simp [u,direction]
  rw [restricted_iff,kernel_over d r w,sv,lift_iff]

end
end BD

