import Constants.Layer

/-! The inverse is only a certificate of unimodularity. All checks
reduce to elementary integer arithmetic. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {D E : Matrix (Fin n) (Fin n) ℤ} {x : Fin n → ℤ}
  {l r u v s : ℤ} {H L J G : ℕ}

def LayerTest (D E : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (s u v l r : ℤ) :=
  2 ≤ n ∧ (∀ i j, Bit (D i j)) ∧ (∀ i j, (D*E) i j = ((1 : Matrix _ _ ℤ) i j)) ∧
  (∀ i, u ≤ (D *ᵥ x) i ∧ (D *ᵥ x) i ≤ v) ∧ u ≤ v ∧
  (scan s x u v).1 ≤ l ∧ r ≤ (scan s x u v).2

theorem LayerTest.extend {h : ℤ} (test : LayerTest D E x s u v l r)
    (pos : 0 < h) (slack : h*s ≤ 1) (old : SpanAt X (h*u) (h*v)) :
    SpanAt (X ⊕ Fin n) (h*l) (h*r) := by
  obtain ⟨len,bd,iv,b,lo,le,ge⟩ := test
  obtain ⟨U,bu,dt,du⟩ := orient_bank (P:=fun z => u ≤ z ∧ z ≤ v) (D:=D) (x:=x) (E:=E)
    bd (by ext;exact iv _ _) (by simpa) b
  apply old.extend (x:=h • x) bu dt
  · intro i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (du i).1 pos.le,mul_le_mul_of_nonneg_left (du i).2 pos.le⟩
  intro t a b
  exact checked_scan pos slack x lo t ((mul_le_mul_of_nonneg_left le pos.le).trans a)
    (b.trans (mul_le_mul_of_nonneg_left ge pos.le))

lemma span_codec (old : SpanAt X (-(H:ℤ)) H) (p : 0<L) (q : Fintype.card X=L) :
    Codec H L := by
  obtain ⟨A,x,b,d,v,c⟩ := old
  exact ⟨X,inferInstance,inferInstance,A,x,A *ᵥ x,q,by omega,b,d,rfl,v,
    fun i m => c i (abs_le.mp m).1 (abs_le.mp m).2⟩

lemma Codec.span (c : Codec H L) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), Fintype.card Y = L ∧
      SpanAt Y (-(H:ℤ)) H := by
  obtain ⟨Y,f,d,A,x,a,q,_,b,t,v,ba,h⟩ := c
  exact ⟨Y,f,d,q,A,x,b,t,by rw [v];exact ba,fun i l r => h i (abs_le.mpr ⟨l,r⟩)⟩

lemma Codec.weaken (c : Codec H L) (le : J ≤ H) : Codec J L := by
  obtain ⟨Y,f,d,A,x,a,q,p,b,t,v,ba,h⟩ := c
  exact ⟨Y,f,d,A,x,a,q,p,b,t,v,ba,fun i l => h i (by omega)⟩

theorem start_layer (test : LayerTest D E x 1 0 1 (-(H:ℤ)) H) : Codec H n := by
  have empty : SpanAt Empty (1*0) (1*1) := by
    refine ⟨1,0,binary_one,det_one,(fun i => nomatch i),?_⟩
    intro t l r
    exact ⟨t,by unfold Bit;omega,0,fun _ => zero_bit,by simp⟩
  have g := test.extend (h:=1) (by decide) (by decide) empty
  rw [one_mul,one_mul] at g
  exact span_codec g (by have := test.1;omega) (by simp)

def Amplifies (G n : ℕ) := ∀ {H L : ℕ}, 0 < H → Codec H L → Codec (H*G) (L+n)

theorem power_layer (test : LayerTest D E x 0 (-1) 1 (-(G:ℤ)) G) : Amplifies G n := by
  intro H L p c
  obtain ⟨Y,f,d,q,r⟩ := c.span
  have old : SpanAt Y ((H:ℤ)*(-1)) ((H:ℤ)*1) := by simpa
  have w := test.extend (h:=H) (by positivity) (by simp) old
  rw [mul_neg,←Nat.cast_mul] at w
  exact span_codec w (by have := test.1;omega) (by simp [q])

end
end BD.Optim
