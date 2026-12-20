import Proof.Positive
import Proof.Allocation

/-! A supplementary consequence of the magnitude bound. All positive
totals below 32 times the mixed-radix volume can be specified by one
signed-column kernel with at most 49 additional coordinates. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {q k n D : ℕ}

theorem PositiveSystem.mono (h : PositiveSystem q k) (le : k ≤ n) : PositiveSystem q n := by
  obtain ⟨X,Y,a,b,A,m,s,r,t,w⟩ := h
  exact ⟨X,Y,a,b,A,m,s,r.trans le,t.trans_le le,w⟩

theorem positive_one : PositiveSystem 1 1 := by
  have r : Rooted (pick () : Unit → ℤ) () := by
    refine ⟨1,binary_one,det_one,?_,one_mulVec _⟩
    ext j; simp [pick]
  exact r.positive (by simp) (by simp [pick,mass])

theorem positive_dyadic (k : ℕ) (lo : 2^(k+1) ≤ q) (hi : q ≤ 2^(k+2)) :
    PositiveSystem q (2*k+4) := by
  obtain ⟨X,f,g,sz,A,v,s,b,d,u,r,t,c⟩ := signed_bank k
  have h : Rooted v s := ⟨A,b,d,r,u⟩
  have l : (2:ℤ)^k*2 ≤ q := by rw [pow_succ] at lo; exact_mod_cast lo
  have e : (q:ℤ) ≤ 2^k*4 := by rw [pow_add] at hi; exact_mod_cast hi
  let a := min ((q:ℤ)-2^k*2) (2^k)
  let m := (q:ℤ)-2^k*2-a
  have pos : (0:ℤ) ≤ 2^k := by positivity
  have sa : 0 ≤ a ∧ a ≤ 2^k := by unfold a; omega
  have sm : 0 ≤ m ∧ m ≤ 2^k := by unfold m a; omega
  obtain ⟨x,bx,ex⟩ := c (-a) (by omega) (by omega)
  obtain ⟨y,by',ey⟩ := c (-m) (by omega) (by omega)
  let R : Matrix (Unit ⊕ Unit) X ℤ := of (Sum.elim (fun _ => x) (fun _ => y))
  have bits : Binary R := by
    rintro (i|i) j
    · exact bx j
    exact by' j
  let w : Unit ⊕ Unit → ℤ := Sum.elim (fun _ => a) (fun _ => m)
  have aug : Rooted (Sum.elim v w) (Sum.inl s) := by
    apply h.extend R bits
    rintro (i|i)
    · change (∑ j, x j * v j) + a = 0
      rw [ex,neg_add_cancel]
    change (∑ j, y j * v j) + m = 0
    rw [ey,neg_add_cancel]
  apply aug.positive
  · simp [sz]; omega
  rw [mass_sum,t]
  have z : mass w = a+m := by simp [mass,w,Fintype.sum_sum_type,abs_of_nonneg sa.1,abs_of_nonneg sm.1]
  rw [z]; unfold m; ring

theorem positive_small (lo : 0 < q) (hi : q < 2^(k+6)) :
    PositiveSystem q (2*k+12) := by
  rcases (show q = 1 ∨ 1 < q by omega) with h|h
  · subst q; exact positive_one.mono (by omega)
  have u := Nat.pow_log_le_self 2 lo.ne'
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have m : Nat.log 2 q < k+6 := by
    by_contra! contra
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) contra).trans u)
  cases eq : Nat.log 2 q with
  | zero => rw [eq] at v; norm_num at v; omega
  | succ a =>
    rw [eq] at u v
    exact (positive_dyadic a u v.le).mono (by omega)

theorem prescribed_large (L : List ℕ) (valid : Valid L k) (large : ∀ d ∈ L, 2 ≤ d)
    (budget : cost L + 3 + 2*k ≤ n) (lo : 32 * 2^(k+1) ≤ q) (hi : q < 32 * volume L) :
    PositiveSystem q (n+49) := by
  let D := q/32
  have target : D < volume L := by unfold D; omega
  have dp : 2^(k+1) ≤ D := by unfold D; omega
  obtain ⟨U,s,j,b,h,e,r,_,_,_,_,m⟩ := mixed_radix L valid budget target
  let v := (U⁻¹).col s
  have root : Rooted v s := ⟨U,b,h,r,source_column h s⟩
  have out : v j = D := e
  have nn : 0 ≤ v j := out.symm ▸ Int.natCast_nonneg D
  have sm : mass v ≤ 8*v j := by
    rw [mass,← add_sum_erase _ _ (mem_univ j),abs_of_nonneg nn,out]
    have w : (2:ℤ)^(k+1) ≤ D := by exact_mod_cast dp
    have t : ∑ i ∈ univ.erase j, |v i| ≤ 6*(D:ℤ)+2^(k+1) := m large
    omega
  obtain ⟨Y,f,g,w,a,sz,hr,t⟩ := root.total j nn sm (q%32)
  apply hr.positive
  · rw [sz,Fintype.card_fin]; omega
  rw [t,out]; unfold D; omega

lemma omit_units (L : List ℕ) (v : Valid L k) :
    ∃ B : List ℕ, Valid B k ∧ (∀ d ∈ B, 2 ≤ d) ∧ cost B ≤ cost L ∧ volume B = volume L := by
  induction L with
  | nil => exact ⟨[],v,by simp,le_rfl,rfl⟩
  | cons d L ih =>
    have u := v d (by simp)
    obtain ⟨B,h,p,s,t⟩ := ih (fun i hi => v i (by simp [hi]))
    by_cases q : d = 1
    · subst d
      refine ⟨B,h,p,s.trans ?_,?_⟩
      · simp [cost]
      change volume B = 1^(4*1-2)*volume L
      simp [t]
    refine ⟨d::B,?_,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · exact u
      exact h i e
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · have := u.2.1; omega
      exact p i e
    · exact Nat.add_le_add_left s _
    exact congrArg (fun z => d^(4*d-2)*z) t

/-- All smaller positive sums, even with repeated or unit radices. -/
theorem prescribed_sum (L : List ℕ) (valid : Valid L k)
    (budget : cost L + 3 + 2*k ≤ n) (lo : 0 < q) (hi : q < 32 * volume L) :
    PositiveSystem q (n+49) := by
  by_cases small : q < 2^(k+6)
  · exact (positive_small lo small).mono (by omega)
  obtain ⟨B,h,l,s,t⟩ := omit_units L valid
  refine prescribed_large B h l (by omega) ?_ (by rw [t]; exact hi)
  rw [pow_add] at small
  rw [pow_succ]; norm_num at small; omega

theorem prescribed_recipe (h : 2 ≤ capacity n) (lo : 0 < q) (hi : q ≤ guaranteed n) :
    PositiveSystem q (n+49) := by
  obtain ⟨v,z,_,r,e,_,a⟩ := recipe_spec h
  have := a.large
  apply prescribed_sum _ v z lo
  unfold guaranteed at hi
  omega

end
end BD

