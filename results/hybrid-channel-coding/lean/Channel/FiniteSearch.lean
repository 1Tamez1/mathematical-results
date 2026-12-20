import Channel.IntegerTest
import Channel.AllTests

/-! A finite decision procedure for the grid test at rational parameters.
This is exhaustive and intended for exact small examples. -/
namespace Channel.Sample
open Presentation.Mesh Regular

variable {n r k M Q l e d b : ℕ}

def gridEq (n r : ℕ) : DecidableEq (Point n r) :=
  fun i j => if h : coord i = coord j then
    isTrue (sample_injective (funext fun a => by simp only [sample,h]))
  else isFalse (fun u => h (congrArg coord u))

def check (F : Matrix n r k Q) (tag : Point n r → Fin M) (E : Finset (Point n r))
    (l e d b : ℕ) : Decidable (Checks F tag E l e d b) := by
  letI := gridEq n r
  unfold Checks
  infer_instance

def search (n r k M Q l e d b : ℕ) : Decidable (IntegerTest n r k M Q l e d b) := by
  letI := gridEq n r
  letI : DecidablePred (fun F : Matrix n r k Q =>
      ∃ (tag : Point n r → Fin M) (E : Finset (Point n r)), Checks F tag E l e d b) :=
    fun F => by
      letI : DecidablePred (fun tag : Point n r → Fin M =>
          ∃ (E : Finset (Point n r)), Checks F tag E l e d b) :=
        fun tag => by
          letI : DecidablePred (fun E => Checks F tag E l e d b) := fun E => check F tag E l e d b
          infer_instance
      infer_instance
  unfold IntegerTest
  infer_instance

def accepts (n r k M Q l e d b : ℕ) : Bool :=
  @decide _ (search n r k M Q l e d b)

theorem accepts_iff (p : 0 < Q) : accepts n r k M Q l e d b = true ↔
    Trial n r k (l/(Q:ℝ)) (e/(Q:ℝ)) (d/(Q:ℝ)) (b/(Q:ℝ)) M := by
  rw [integer_iff n r k M p]
  exact @decide_eq_true_iff _ (search n r k M Q l e d b)

lemma can_send (n r k Q l e d b : ℕ) :
    IntegerTest n r k (sites n r) Q l e d b := by
  let tag : Point n r ≃ Fin (sites n r) := Fintype.equivFin _
  let F : Matrix n r k Q := fun _ _ => 0
  have z {u : ℕ} (x : Fin u → ℕ) : gap x x = 0 := by
    exact Nat.eq_zero_of_le_zero ((gap_nat x x _).mpr fun _ => ⟨le_rfl,le_rfl⟩)
  refine ⟨F,tag,∅,by simp,fun i j => ?_,?_⟩
  · exact (z (values (F i))).le.trans (Nat.zero_le _)
  intro i _ j _ eq _
  rw [tag.injective eq,z,zero_mul]
  exact Nat.zero_le _

lemma some_test (n r k Q l e d b : ℕ) :
    ∃ M, IntegerTest n r k M Q l e d b :=
  ⟨_,can_send n r k Q l e d b⟩

def optimum (n r k Q l e d b : ℕ) :=
  letI : DecidablePred (fun M => IntegerTest n r k M Q l e d b) :=
    fun M => search n r k M Q l e d b
  Nat.find (some_test n r k Q l e d b)

theorem result (n r k Q l e d b : ℕ) :
    let N := optimum n r k Q l e d b
    IntegerTest n r k N Q l e d b ∧ N ≤ sites n r ∧
      ∀ M, IntegerTest n r k M Q l e d b → N ≤ M := by
  letI : DecidablePred (fun M => IntegerTest n r k M Q l e d b) :=
    fun M => search n r k M Q l e d b
  have a := some_test n r k Q l e d b
  exact ⟨Nat.find_spec a,Nat.find_min' a (can_send n r k Q l e d b),
    fun _ g => Nat.find_min' a g⟩

theorem optimum_eq (n r k : ℕ) (p : 0 < Q) (l e d b : ℕ) :
    optimum n r k Q l e d b =
    minimum (Trial n r k (l/(Q:ℝ)) (e/(Q:ℝ)) (d/(Q:ℝ)) (b/(Q:ℝ))) := by
  have h := result n r k Q l e d b
  have u := (integer_iff n r k _ p l e d b).mpr h.1
  exact le_antisymm (h.2.2 _ ((integer_iff n r k _ p l e d b).mp
    (min_spec ⟨_,u⟩))) (min_le_code u)

end Channel.Sample
