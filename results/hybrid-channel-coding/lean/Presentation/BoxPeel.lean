import Presentation.BoxChain

/-! Remove the highest occupied degree using small fillings. The cost
per step depends on the number of cofaces, not the size of the domain. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

def Below (S : Cells Y) (F : Y → Co X) (k : ℕ) :=
  ∀ y, k < S.dim y → F y = 0

def Degree (S : Cells Y) (d : ℕ) :=
  ∀ y, (S.up y).card ≤ d

lemma Below.closed (v : Below S F k) (p : Boundary S F) (y : Y) (e : k ≤ S.dim y) :
    cob (F y) = 0 := by
  rw [p y]
  exact sum_eq_zero fun z u => v z (by rw [S.rises u]; omega)

lemma self_cancel (f : Co X) : f + f = 0 := by
  funext s
  exact CharTwo.add_self_eq_zero _

variable [Fintype X]

def Limited (S : Cells Y) (F : Y → Co X) (a : ℝ) :=
  ∀ y, mass (S.dim y+1) (F y) ≤ a

structure Top (S : Cells Y) (F G : Y → Co X) (k : ℕ) (a : ℝ) : Prop where
  bound : ∀ y, mass (S.dim y) (G y) ≤ a
  zero : ∀ y, S.dim y ≠ k → G y = 0
  fill : ∀ y, S.dim y = k → cob (G y) = F y

lemma make_top [Nonempty X] (v : Below S F k) (p : Boundary S F)
    (w : Limited S F a) : ∃ G, Top S F G k a := by
  have t (y : Y) : ∃ g : Co X, mass (S.dim y) g ≤ a ∧
        (S.dim y ≠ k → g = 0) ∧ (S.dim y = k → cob g = F y) := by
    by_cases h : S.dim y = k
    · obtain ⟨g,b,c⟩ := cofilling (S.dim y) (F y) (v.closed p y h.ge)
      exact ⟨g,c.trans (w _),fun f => (f h).elim,fun _ => b⟩
    exact ⟨0,by rw [mass_zero]; exact (mass_nonneg _ _).trans (w y),fun _ => rfl,
      fun f => (h f).elim⟩
  choose G b e z using t
  exact ⟨G,b,e,z⟩

lemma Top.vanish (p : Top S F G k a) (v : Below S F k)
    (y : Y) (h : k ≤ S.dim y) : improve S F G y = 0 := by
  have t : faces S.up G y = 0 :=
    sum_eq_zero fun z u => p.zero z (by rw [S.rises u]; omega)
  rw [improve,t,add_zero]
  rcases h.eq_or_lt with e|e
  · rw [p.fill y e.symm,self_cancel]
  rw [v y e,p.zero y (by omega),cob_zero,add_zero]

lemma Top.estimate (p : Top S F G k a) (v : Below S F k) (w : Limited S F a)
    (q : Degree S d) (ha : 0 ≤ a) : Limited S (improve S F G) ((d+1 : ℝ)*a) := by
  intro y
  by_cases h : k ≤ S.dim y
  · rw [p.vanish v y h,mass_zero]
    positivity
  rw [improve,p.zero y (by omega),cob_zero,add_zero]
  refine (mass_add _ _ _).trans ?_
  rw [add_mul,one_mul,add_comm ((d:ℝ)*a) a]
  refine add_le_add (w y) ((mass_sum _ _ _).trans ?_)
  calc
    _ ≤ ∑ _z ∈ S.up y, a :=
      sum_le_sum fun z u => by rw [← S.rises u]; exact p.bound z
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q y) ha

theorem Sends.peel [Nonempty X] (p : Sends S F) (v : Below S F (k+1))
    (w : Limited S F a) (q : Degree S d) (ha : 0 ≤ a) :
    ∃ H : Y → Co X, Sends S H ∧ Below S H k ∧ Limited S H ((d+1 : ℝ)*a) := by
  obtain ⟨G,r⟩ := make_top v p.law w
  exact ⟨Mesh.improve S F G,p.improve (fun y u => r.zero y (by rw [S.bottom u]; omega)),
      fun y e => r.vanish v y e,r.estimate v w q ha⟩

end
end Presentation.Mesh
