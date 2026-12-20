import Constants.QuartetStep

/-! All earlier parity comparisons are retained, so two auxiliary masks
can be selected at any later stage. Values are kept newest first. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}
variable {f : ℕ → ℕ} {a b d c e k m q : ℕ} {v : List ℕ}

def past (v : List ℕ) (i j : ℕ) := (v[i-j]?).getD 0

def Built (f : ℕ → ℕ) (n H i : ℕ) (v : List ℕ) :=
  ∃ z : Fin n → ℤ, (∀ j, j ≤ i →
      (past v i j:ℤ) ≤ observe (labels f n) (points (f j)) ⬝ᵥ z) ∧
    ∀ x : Fin n, x.val < i → ∃ r, Line (sub (labels f n)) H x r ∧ |r ⬝ᵥ z| ≤ 1

lemma Prefix.behind (h : Prefix f n H n) (u : d ≤ m) (l : m < n) :
    Behind (labels f n) ⟨m,l⟩ (points (f d)) := by
  intro j hj
  change points (f (j.val+1)) ⊆ _ at hj
  have t := h.sequence (i:=j.val+1) (j:=d) (by omega) (by omega) hj
  exact show j.val < m by omega

lemma Built.advance (h : Prefix f n H n) (l : m < n)
    (s : Built f n H m v)
    (step : ∀ z : Fin n → ℤ, (∀ j, j ≤ m →
      (past v m j:ℤ) ≤ observe (labels f n) (points (f j)) ⬝ᵥ z) →
      ∃ (r : Fin n → ℤ) (c : ℤ), Line (sub (labels f n)) H ⟨m,l⟩ r ∧
        |r ⬝ᵥ (z+Pi.single ⟨m,l⟩ c)| ≤ 1 ∧
        (a:ℤ) ≤ observe (labels f n) (points (f (m+1))) ⬝ᵥ (z+Pi.single ⟨m,l⟩ c)) :
    Built f n H (m+1) (a::v) := by
  obtain ⟨z,t,g⟩ := s
  obtain ⟨r,w,rr,ok,goal⟩ := step z t
  let ix : Fin n := ⟨m,l⟩
  refine ⟨z+Pi.single ix w,?_,?_⟩
  · intro j lj
    rcases Nat.eq_or_lt_of_le lj with eq|lt
    · subst j;simpa [past,ix] using goal
    have le : j ≤ m := by omega
    have p : observe (labels f n) (points (f j)) ix = 0 := (h.behind le l).zero le_rfl
    rw [dotProduct_add,dotProduct_single,p,zero_mul,add_zero]
    simpa [past,show m+1-j=m-j+1 by omega] using t j le
  intro j lj
  by_cases eq : j=ix
  · subst j;exact ⟨r,rr,ok⟩
  have lt : j < ix := lt_of_le_of_ne (show j.val ≤ m by omega) eq
  obtain ⟨u,b,x⟩ := g j lt
  exact ⟨u,b,by rwa [dotProduct_add,dotProduct_single,b.low ix lt,zero_mul,add_zero]⟩

lemma Built.first (h : Prefix f n H n) (l : m < n) (s : Built f n H m v)
    (one : rate (points (f (m+1))) = 1) : Built f n H (m+1) (1::v) := by
  apply s.advance h l
  intro z _
  exact singleton_step (i:=⟨m,l⟩) h.frame one (fun i => h.bound i i.isLt) z

def advancePrice (v : List ℕ) (m a b q : ℕ) :=
  q+(q-1)*past v m m+past v m a+past v m b

lemma Built.more (h : Prefix f n H n) (l : m < n) (s : Built f n H m v)
    (p : a≤m) (r : b≤m) (rateEq : (q:ℤ)=rate (points (f (m+1))))
    (d : Quartet (points (f m)) (points (f a)) (points (f b)) (points (f (m+1))) F) :
    Built f n H (m+1) (advancePrice v m a b q::v) := by
  apply s.advance h l
  intro z g
  obtain ⟨u,y,ln,hi,big⟩ := Quartet.step (i:=⟨m,l⟩) d h.frame
    (h.behind le_rfl l) (h.behind p l) (h.behind r l) (fun i => h.bound i i.isLt) z
  refine ⟨u,y,ln,hi,le_trans ?_ big⟩
  have qp : (1:ℤ)≤q := rateEq.symm ▸ rate_pos _
  have gq : 1≤q := by exact_mod_cast qp
  unfold advancePrice
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub gq,Nat.cast_one,rateEq]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (g m le_rfl) (sub_nonneg.mpr (rate_pos _)))) (g a p)) (g b r)



theorem Built.deliver {D : ℕ} (h : Prefix f n H n) (s : Built f n H n v)
    (pn : 0 < n) (code : Codec H k) (pay : D ≤ H*(1+past v n n)) :
    Realized (n+k+2) D := by
  letI : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  let S := labels f n
  let pack := h.frame
  obtain ⟨z,t,g⟩ := s
  choose r hr dr using fun i => g i i.isLt
  let C := Matrix.of r
  let P := observe S (points (f n))
  have hz : (past v n n:ℤ) ≤ |P ⬝ᵥ z| := (t n le_rfl).trans (le_abs_self _)
  rw [show n+k+2=Fintype.card (Fin n)+k+2 by simp]
  exact circuit (C:=C) (p:=P) (z:=z) code (fun i => (hr i).diag)
    (fun i => (hr i).low) (fun i => (hr i).cost)
    (fun j => (fee _ _).trans (h.bound _ j.isLt)) pack.det (fun i => (hr i).bits)
    (pack.par_bits _) dr (le_trans (by exact_mod_cast pay : (D:ℤ) ≤ H*(1+(past v n n:ℤ)))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) (by positivity)))


end
end BD.Optim.Cube
