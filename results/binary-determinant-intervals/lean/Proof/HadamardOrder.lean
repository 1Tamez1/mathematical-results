import Proof.Endpoints

/-! Translating ordinary Hadamard orders to and from the normalized
finite-type formulation, and discharging the tensor-order hypotheses. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def Sign {X Y : Type} (A : Matrix X Y ℤ) := ∀ i j, A i j = 1 ∨ A i j = -1

def HadamardOrder (n : ℕ) :=
  ∃ A : Square n, Sign A ∧ Aᵀ * A = (n:ℤ) • (1:Square n)

def Generated (n : ℕ) := ∃ i j : ℕ, n = 2^i * 12^j

variable {n m : ℕ}

lemma sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

lemma sign_sq {a : ℤ} (ha : a = 1 ∨ a = -1) : a*a = 1 := by
  rcases ha with rfl|rfl <;> decide

lemma normalized (hn : 0 < n) (h : HadamardOrder n) : Presentation.DetRange.Order n := by
  obtain ⟨A,b,g⟩ := h
  let z : Fin n := ⟨0,hn⟩
  refine ⟨Fin n,inferInstance,Fintype.card_fin _,⟨⟨fun i j => A i z * A i j,z,
    fun i => sign_sq (b i z),fun i j => sign_mul (b i z) (b i j),?_⟩⟩⟩
  intro i j
  calc
    _ = ∑ r, A r i * A r j := by
      apply sum_congr rfl
      intro r _
      rcases b r z with e|e <;> simp [e]
    _ = _ := by
      change (Aᵀ * A) i j = _
      rw [g,smul_apply,one_apply,Fintype.card_fin]
      split <;> simp

lemma normalized_to_order (h : Presentation.DetRange.Order n) : HadamardOrder n := by
  obtain ⟨X,f,s,⟨H⟩⟩ := h
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin n) = Fintype.card X by simp [s])
  refine ⟨of (fun i j => H.H (e i) (e j)),fun i j => H.sign _ _,?_⟩
  ext i j
  calc
    _ = ∑ r, H.H r (e i) * H.H r (e j) := e.sum_comp (fun r => H.H r (e i) * H.H r (e j))
    _ = _ := by
      rw [H.dot,s,e.injective.eq_iff,smul_apply,one_apply]
      split <;> simp

theorem order_iff (hn : 0 < n) : HadamardOrder n ↔ Presentation.DetRange.Order n :=
  ⟨normalized hn,normalized_to_order⟩

theorem tensor_hadamard (i j : ℕ) : HadamardOrder (2^i * 12^j) :=
  normalized_to_order (tensor_order i j)

lemma Generated.pos (h : Generated n) : 0 < n := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

lemma Generated.mul (h : Generated n) (g : Generated m) : Generated (n*m) := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := g
  exact ⟨i+a,j+b,by ring⟩

lemma Generated.pow (h : Generated n) (k : ℕ) : Generated (n^k) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i*k,j*k,by rw [mul_pow,pow_mul,pow_mul]⟩

lemma dyadic (k : ℕ) : Generated (2^k) := ⟨k,0,by simp⟩
lemma dozen (k : ℕ) : Generated (12^k) := ⟨0,k,by simp⟩
lemma Generated.hadamard (h : Generated n) : HadamardOrder n := by
  obtain ⟨i,j,rfl⟩ := h
  exact tensor_hadamard i j

lemma Generated.block (h : Generated n) : HadamardOrder (4*n) :=
  ((show Generated 4 from dyadic 2).mul h).hadamard

end
end BD
