import Presentation.BoxDigit

/-! The digital message can vary arbitrarily with the input, while the
bounded real encoder must be the same Lipschitz map on the whole cube. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

structure RealCode (r k M : ℕ) (L : ℝ) where
  analog : Vector r → Vector k
  digital : Vector r → Fin M
  decode : Fin M → Vector k → Vector r
  bounded : ∀ {x}, Cube x → Cube (analog x)
  lip : ∀ {x y t}, Cube x → Cube y → 0 ≤ t → Within t x y →
    Within (L*t) (analog x) (analog y)

def radius (ε : ℝ) (n : ℕ) := ⌊(ε+ε) * (n+1:ℕ)⌋₊

structure Sampling (k m n : ℕ) (L δ : ℝ) : Prop where
  pos : 0 < m
  allow : 0 ≤ δ
  fine : ((k+k:ℕ):ℝ)+1 ≤ δ * m
  dense : L * m ≤ (n+1:ℕ)

variable (C : RealCode r k M L)

def RealCode.Good (ε δ : ℝ) (x : Vector r) :=
  ∀ y, Within δ (C.analog x) y → Within ε x (C.decode (C.digital x) y)

def RealCode.Reliable (n : ℕ) (ε δ p : ℝ) :=
  ∃ D : Finset (Point n r), fraction n r D.card ≤ p ∧
    ∀ x, x ∉ D → C.Good ε δ (sample x)

def RealCode.label (m : ℕ) (x : Point n r) :=
  digitize m (C.bounded (sample_cube x))

lemma RealCode.unitSteps (b : Sampling k m n L δ) :
    UnitSteps (C.label (n:=n) m) := by
  intro x y t
  refine digit_step _ _ (C.lip (sample_cube x) (sample_cube y)
    (by positivity) (sample_step t)) ?_
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact b.dense

lemma RealCode.resolve (b : Sampling k m n L δ) {x y : Point n r}
    (g : C.Good ε δ (sample x)) (h : C.Good ε δ (sample y))
    (e : C.digital (sample x) = C.digital (sample y))
    (v : Close (k+k) (C.label m x) (C.label m y)) :
    Close (radius ε n) x y := by
  have t := digit_near (C.bounded (sample_cube x)) (C.bounded (sample_cube y)) v b.fine b.pos
  have u := g _ t
  rw [e] at u
  exact sample_close (u.triangle (h _ (Within.self _ b.allow)))

lemma RealCode.discrete (b : Sampling k m n L δ) (e : C.Reliable n ε δ p) :
    ∃ A : Encoder n r m k (radius ε n) M, fraction n r A.bad.card ≤ p := by
  obtain ⟨D,u,v⟩ := e
  exact ⟨⟨C.label m,C.digital ∘ sample,D,C.unitSteps b,
    fun i j => C.resolve b (v _ i) (v _ j)⟩,u⟩

end
end Presentation.Mesh
