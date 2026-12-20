import Channel.PairTest
import Channel.Quantized

/-! All test variables and all inequalities are finite or integral.
The four nonnegative real parameters have common denominator Q. -/
namespace Channel.Sample
open Presentation.Mesh MeasureTheory Regular
open scoped Classical
noncomputable section

variable {n r k M Q : ℕ}

def sites (n r : ℕ) := Fintype.card (Point n r)
def scale (n r Q : ℕ) := sites n r * (Q*(n+1))
abbrev Matrix (n r k Q : ℕ) := Point n r → Fin k → Fin (scale n r Q+1)

lemma sites_eq (n r : ℕ) : sites n r = (n+1)^r := point_count _ _
lemma sites_pos (n r : ℕ) : 0 < sites n r := by rw [sites_eq]; positivity

def Checks (F : Matrix n r k Q) (tag : Point n r → Fin M) (E : Finset (Point n r))
    (l e d b : ℕ) :=
  E.card * Q ≤ b * sites n r ∧
  (∀ i j, gap (values (F i)) (values (F j)) ≤ sites n r * (l * gap (digits i) (digits j))) ∧
  ∀ i, i ∉ E → ∀ j, j ∉ E → tag i = tag j →
    gap (values (F i)) (values (F j)) ≤ sites n r * ((d+d)*(n+1)) →
    gap (digits i) (digits j) * Q ≤ (e+e) * (n+1)

def IntegerTest (n r k M Q l e d b : ℕ) :=
  ∃ (F : Matrix n r k Q) (tag : Point n r → Fin M) (E : Finset (Point n r)),
    Checks F tag E l e d b

lemma bridge (f : Point n r → Vec k) (F : Matrix n r k Q) (p : 0 < Q)
    (a : ∀ i, Cube (f i)) (g : Agrees (Q*(n+1)) f F)
    (tag : Point n r → Fin M) (E : Finset (Point n r)) (l e d b : ℕ) :
    Feasible f tag E (l/(Q:ℝ)) (e/(Q:ℝ)) (d/(Q:ℝ)) (b/(Q:ℝ)) ↔ Checks F tag E l e d b := by
  have pq : 0 < (Q:ℝ) := by exact_mod_cast p
  have noise (i j) : Within ((d:ℝ)/Q+d/Q) (f i) (f j) ↔
      gap (values (F i)) (values (F j)) ≤ sites n r * ((d+d)*(n+1)) := by
    have t : (d:ℝ)/Q+d/Q = (((d+d)*(n+1):ℕ):ℝ)/((Q*(n+1):ℕ):ℝ) := by
      push_cast
      field_simp
    rw [t]
    exact g _ _ _
  have speed (i j) : Within ((l:ℝ)/Q * dist (sample i) (sample j)) (f i) (f j) ↔
      gap (values (F i)) (values (F j)) ≤ sites n r * (l * gap (digits i) (digits j)) := by
    rw [sample_dist,div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul]
    exact g _ _ _
  have error (i j : Point n r) : Within ((e:ℝ)/Q+e/Q) (sample i) (sample j) ↔
      gap (digits i) (digits j) * Q ≤ (e+e) * (n+1) := by
    rw [within_dist (by positivity),sample_dist,← add_div,
      div_le_div_iff₀ (by positivity) pq]
    exact_mod_cast Iff.rfl
  have risk : fraction n r E.card ≤ b/(Q:ℝ) ↔ E.card * Q ≤ b * sites n r := by
    rw [fraction,div_le_div_iff₀ (by positivity) pq,sites_eq]
    exact_mod_cast Iff.rfl
  simp only [Feasible,Checks,risk,a,forall_const,true_and,speed,noise,error]

theorem integer_iff (n r k M : ℕ) (p : 0 < Q) (l e d b : ℕ) :
    Trial n r k (l/(Q:ℝ)) (e/(Q:ℝ)) (d/(Q:ℝ)) (b/(Q:ℝ)) M ↔
      IntegerTest n r k M Q l e d b := by
  rw [finite_iff n r k M (by positivity) (by positivity)]
  have t : 0 < Q*(n+1) := by positivity
  constructor
  · rintro ⟨f,tag,E,h⟩
    obtain ⟨F,z⟩ := discretize f t h.2.1
    exact ⟨F,tag,E,(bridge f F p h.2.1 z tag E l e d b).mp h⟩
  rintro ⟨F,tag,E,h⟩
  let f (i) := fromNat (scale n r Q) (values (F i))
  have a : ∀ i, Cube (f i) := fun i => from_bound (Nat.mul_pos (sites_pos _ _) t) _
  exact ⟨f,tag,E,(bridge f F p a (digits_agree t (sites_pos n r) F) tag E l e d b).mpr h⟩

end
end Channel.Sample
