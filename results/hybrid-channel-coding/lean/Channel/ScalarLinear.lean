import Channel.ScalarPrescribed

/-! Return to the Lipschitz model, with the same alphabet, noise
radius and count of seeds. The explicit expression includes the entire
zero-noise case and every integral boundary of the risk allowance. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {m r M P : ℕ} {ε L p δ : ℝ}

def linear (L : ℝ) (t : ℝ) := L*t

lemma linear_shape (l : 1 ≤ L) : Shape (linear L) := by
  refine ⟨mul_zero _,fun a _ b _ h => mul_le_mul_of_nonneg_left h (zero_le_one.trans l),
    ?_,⟨convex_Icc 0 1,?_⟩,fun _ h => le_mul_of_one_le_left h.1 l⟩
  · unfold linear
    fun_prop
  intro x _ y _ a b _ _ _
  simp only [smul_eq_mul,linear]
  exact le_of_eq (by ring)

def lip (l : 0 ≤ L) (C : Code r M (linear L)) : RealCode r 1 M L where
  analog := C.analog
  digital := C.digital
  decode := C.decode
  bounded := fun u => C.bounded u
  lip := by
    intro x y t u v a h i
    have q := mul_le_mul_of_nonneg_left ((within_dist a).mp h) l
    exact ⟨(C.control u v i).1.trans (add_le_add le_rfl q),
      (C.control u v i).2.trans (add_le_add le_rfl q)⟩

lemma lip_legal (l : 0 ≤ L) (C : Code r M (linear L)) : Legal (lip l C) :=
  ⟨C.tag,C.table⟩

lemma recover (C : RealCode r 1 M L) : Controlled (linear L) C.analog :=
  fun _ _ u v => C.lip u v dist_nonneg ((within_dist dist_nonneg).mpr le_rfl)

lemma shared (l : 0 ≤ L) (w : Family r (linear L) ε δ p M P) :
    Shared r 1 L ε δ p M P := by
  obtain ⟨a,F,E,b,h,q⟩ := w
  exact ⟨a,fun i => lip l (F i),E,fun i => lip_legal _ _,b,h,q⟩

lemma real_iff (a : 0 < P) (l : 0 ≤ L) :
    Seed.Budget (coins P) r 1 L ε δ p M ↔ Fixed r (linear L) ε δ p P M := by
  constructor
  · rintro ⟨F,j,v⟩
    exact ⟨a,fun i => convert (F i) (j.legal i) (recover (F i)),v⟩
  rintro ⟨_,F,g⟩
  exact ⟨fun i => lip l (F i),Channel.Joint.of_countable l (fun i => lip_legal _ (F i)),g⟩

theorem scalar (m : ℕ) (a : 0 < P) (h : Admissible L ε δ p) :
    let T := fee m P (linear L) ε δ p
    Order (Seed.Budget (coins P) (1+m) 1 L ε δ p) T (constant m) ∧
    Order (fun M => Shared (1+m) 1 L ε δ p M P) T (constant m) := by
  have l := zero_le_one.trans h.slope
  obtain ⟨⟨w,_⟩,_,i,g,t⟩ := prescribed (linear_shape h.slope) m a h.acc h.coarse h.noise
    h.bounded h.risk h.half
  have e := shared l g
  exact ⟨⟨fun j v => w j ((real_iff a l).mp v),i,Seed.of_shared e l,t⟩,
    fun j v => w j ((real_iff a l).mp (Seed.of_shared v l)),i,e,t⟩

theorem messages (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (P : ℕ) (L ε δ p : ℝ), 0 < P → Admissible L ε δ p →
      let N := 1/ε
      let T := max (N^(m-⌊p*(P:ℝ)⌋₊)) (max (max 1 (N^(1+m)*δ))
        (N^m * (δ / max δ (L*(p*ε)))))
      let A := Seed.size (coins P) (1+m) 1 L ε δ p
      Seed.Budget (coins P) (1+m) 1 L ε δ p A ∧ T ≤ D*A ∧ (A:ℝ) ≤ D*T := by
  exact ⟨constant m,constant_one m,fun _ _ _ _ _ a h => (scalar m a h).1.minimum_bounds⟩

end
end Channel.Modulus.Seeded
