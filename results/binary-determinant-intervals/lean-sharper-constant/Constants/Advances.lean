import Constants.Delivery

/-! A sequence of triangular rows. Keep a large parity response by
choosing the next row after the previous solution is known. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [LinearOrder X] {H n k D : ℕ}

structure Line (E : Matrix X X ℤ) (H : ℕ) (i : X) (r : X → ℤ) : Prop where
  diag : |r i|=1
  low : ∀ j, i < j → r j=0
  cost : ∀ j, |r j| ≤ 2*(H:ℤ)
  bits : ∀ j, Bit ((r ᵥ* E) j)

def Advances (E : Matrix X X ℤ) (H : ℕ) (i : X) (p l : X → ℤ) (q : ℤ) :=
  ∀ z : X → ℤ, ∃ (r : X → ℤ) (a : ℤ), Line E H i r ∧
    |r ⬝ᵥ (z+Pi.single i a)| ≤ 1 ∧
    q+(q-1)*|l ⬝ᵥ z| ≤ |p ⬝ᵥ (z+Pi.single i a)|

lemma signed (q t : ℤ) (pq : 0 ≤ q) :
    ∃ d : ℤ, |d|=1 ∧ |q*d-t|=q+|t| := by
  rcases le_total 0 t with u|u
  · exact ⟨-1,by norm_num,by rw [mul_neg_one,abs_of_nonpos (by omega : -q-t ≤ 0),abs_of_nonneg u];omega⟩
  exact ⟨1,by norm_num,by rw [mul_one,abs_of_nonneg (by omega : 0 ≤ q-t),abs_of_nonpos u];omega⟩

lemma one_big {S : Finset J} (ne : S.Nonempty) (f : J → ℤ) {w : ℤ}
    (eq : ∑ i ∈ S, f i = S.card*w) : ∃ i ∈ S, |w| ≤ |f i| := by
  by_contra! h
  have v := sum_lt_sum_of_nonempty ne h
  rw [sum_const,nsmul_eq_mul] at v
  have t := (abs_sum_le_sum_abs f S).trans_lt v
  rw [eq,abs_mul,Int.abs_natCast] at t
  exact lt_irrefl _ t

theorem advance {E : Matrix X X ℤ} {i : X} {p l : X → ℤ} {q : ℤ}
    (qp : 1 ≤ q) (S : Finset J) (card : (S.card:ℤ)=q) (R : J → X → ℤ)
    (good : ∀ j ∈ S, Line E H i (R j))
    (scale : ∀ j ∈ S, p i*(R j i) = q)
    (avg : ∑ j ∈ S, R j = (q-1) • l + p) : Advances E H i p l q := by
  intro z
  obtain ⟨d,hd,ed⟩ := signed q ((q-1)*(l ⬝ᵥ z)) (by omega)
  let a (j) := R j i * (d-R j ⬝ᵥ z)
  let f (j) := p ⬝ᵥ (z+Pi.single i (a j))
  have fe (j) (hj : j ∈ S) : f j = p ⬝ᵥ z + q*(d-R j ⬝ᵥ z) := by
    unfold f a;rw [dotProduct_add,dotProduct_single,←mul_assoc,scale j hj]
  have sum : ∑ j ∈ S, f j = (S.card:ℤ) * (q*d-(q-1)*(l ⬝ᵥ z)) := by
    rw [sum_congr rfl fe,sum_add_distrib,←mul_sum,sum_sub_distrib,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←sum_dotProduct,avg,add_dotProduct,
      smul_dotProduct,smul_eq_mul,card]
    ring
  obtain ⟨j,hj,big⟩ := one_big (card_pos.mp (by omega)) f sum
  have t := good j hj
  refine ⟨R j,a j,t,?_,?_⟩
  · have u : R j i * R j i = 1 := by
      rw [←sq,←sq_abs,t.diag,one_pow]
    unfold a
    rw [dotProduct_add,dotProduct_single,←mul_assoc,u,one_mul,add_sub_cancel,hd]
  rw [ed,abs_mul,abs_of_nonneg (by omega : 0≤q-1)] at big
  exact big

variable {E : Matrix (Fin n) (Fin n) ℤ} {P : ℕ → Fin n → ℤ} {q : Fin n → ℤ} {V : ℕ → ℤ}

lemma collect (start : V 0 = 0)
    (next : ∀ i : Fin n, V (i.val+1) = q i+(q i-1)*V i.val)
    (pos : ∀ i, 1 ≤ q i) (play : ∀ i : Fin n, Advances E H i (P (i.val+1)) (P i.val) (q i))
    (u : k ≤ n) :
    ∃ z : Fin n → ℤ, V k ≤ |P k ⬝ᵥ z| ∧
      ∀ i : Fin n, i.val < k → ∃ r, Line E H i r ∧ |r ⬝ᵥ z| ≤ 1 := by
  induction k with
  | zero => exact ⟨0,start.le.trans (abs_nonneg _),fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨z,hz,g⟩ := ih (by omega)
    let i : Fin n := ⟨k,u⟩
    obtain ⟨r,a,l,e,v⟩ := play i z
    refine ⟨z+Pi.single i a,?_,?_⟩
    · change V (i.val+1) ≤ _
      rw [next]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (pos i)))).trans v
    intro j lt
    by_cases h : j=i
    · subst j;exact ⟨r,l,e⟩
    have le : j < i := lt_of_le_of_ne (show j.val ≤ k from Nat.le_of_lt_succ lt) h
    obtain ⟨s,t,b⟩ := g j le
    refine ⟨s,t,?_⟩
    rw [dotProduct_add,dotProduct_single,t.low i le,zero_mul,add_zero]
    exact b

theorem realize [Nonempty (Fin n)] (code : Codec H k)
    (start : V 0 = 0)
    (next : ∀ i : Fin n, V (i.val+1) = q i+(q i-1)*V i.val)
    (pos : ∀ i, 1 ≤ q i) (play : ∀ i : Fin n, Advances E H i (P (i.val+1)) (P i.val) (q i))
    (det : E.det=1) (out : ∀ j, Bit ((P n ᵥ* E) j)) (cost : ∀ j, |P n j| ≤ 2*(H:ℤ))
    (high : (D:ℤ) ≤ H*(1+V n)) :
    Realized (n+k+2) D := by
  obtain ⟨z,hz,ok⟩ := collect start next pos play (le_refl n)
  choose r hr dr using fun i => ok i i.isLt
  let C := Matrix.of r
  rw [show n+k+2=Fintype.card (Fin n)+k+2 by simp]
  exact circuit (C:=C) (p:=P n) (z:=z) code (fun i => (hr i).diag)
    (fun i => (hr i).low) (fun i => (hr i).cost) cost det (fun i => (hr i).bits)
      out dr (high.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) (by positivity)))


end
end BD.Optim.Cube
