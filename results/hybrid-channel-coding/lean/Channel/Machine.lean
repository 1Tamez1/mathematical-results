import Channel.PacketNumber
import Channel.SeedCapacity

/-! A common decoder for all public seeds. The arithmetic and real
programs have the same finite types. The latter must obey the original
problem, including the Borel exceptional certificates. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

structure Machine (r k M P : ℕ) (α : Type) where
  wire : Fin P → (Fin r → α) → Fin k → α
  tag : Fin P → (Fin r → α) → Fin M
  read : Fin M → (Fin k → α) → Fin r → α
  flag : Fin P → (Fin r → α) → Bool

structure Sound (D : Machine r k M P ℝ) (L ε δ p : ℝ) : Prop where
  pos : 0 < P
  bound : ∀ t {x}, Cube x → Cube (D.wire t x)
  lip : ∀ t {x y u}, Cube x → Cube y → 0 ≤ u → Within u x y →
    Within (L*u) (D.wire t x) (D.wire t y)
  tag : ∀ t, Measurable (D.tag t)
  read : Measurable (Function.uncurry D.read)
  flag : ∀ t, MeasurableSet {x | D.flag t x}
  good : ∀ t x, Cube x → D.flag t x = false →
    ∀ y, Within δ (D.wire t x) y → Within ε x (D.read (D.tag t x) y)
  risk : ∀ x, Cube x → ((univ.filter (fun t => D.flag t x)).card:ℝ) ≤ p*P

variable {D : Machine r k M P ℝ} {A : Machine r k M P ℚ}

theorem Sound.shared (b : Sound D L ε δ p) : Shared r k L ε δ p M P := by
  let C (t : Fin P) : RealCode r k M L :=
    ⟨D.wire t,D.tag t,D.read,b.bound t,b.lip t⟩
  refine ⟨b.pos,C,fun t => {x | D.flag t x},fun t => ⟨b.tag t,b.read⟩,b.flag,?_,?_⟩
  · intro t x u h
    have e : D.flag t x = false := Bool.eq_false_iff.mpr h
    exact b.good t x u e
  intro x u
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (b.risk x u)
  intro t h
  exact mem_filter.mpr ⟨mem_univ _, inFilter (x:=t) h⟩

structure Refines (A : Machine r k M P ℚ) (D : Machine r k M P ℝ) : Prop where
  wire : ∀ t x, over (A.wire t x) = D.wire t (over x)
  tag : ∀ t x, A.tag t x = D.tag t (over x)
  read : ∀ b y, over (A.read b y) = D.read b (over y)
  flag : ∀ t x, A.flag t x = D.flag t (over x)

def Executes (A : Machine r k M P ℚ) (e d a : ℚ) :=
  0 < P ∧ ∀ x, UnitPoint x →
    ((univ.filter (fun t => A.flag t x)).card:ℚ) ≤ a*P ∧
    ∀ t, A.flag t x = false → ∀ w : Fin k → ℚ, (∀ i, |w i| ≤ d) →
      Near e x (A.read (A.tag t x) (A.wire t x + w))

theorem Refines.executes (f : Refines A D) (b : Sound D L e d a) : Executes A e d a := by
  refine ⟨b.pos,fun x u => ⟨?_,?_⟩⟩
  · simp only [f.flag]
    exact_mod_cast b.risk _ (unit_over u)
  intro t h w v
  rw [f.flag] at h
  apply (near_over _ _ _).mp
  rw [f.read,f.tag]
  apply b.good t _ (unit_over u) h
  rw [← f.wire]
  exact disturbed v

end Channel.Arithmetic
