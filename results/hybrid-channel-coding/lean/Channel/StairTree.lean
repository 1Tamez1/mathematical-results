import Channel.StairScale

/-! Disjoint interiors of the binary intervals, and weighted counts
of starts and ends of the intervals at a given cut. -/
namespace Channel.Modulus.Lengths
open Presentation.Mesh MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section

variable {ω : ℝ → ℝ} {a x y : ℝ} {n : ℕ}
abbrev Word (n : ℕ) := Tuple Bool n

lemma word_size (n : ℕ) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card (Word n × Bool) = _
    rw [Fintype.card_prod,ih,Fintype.card_bool,pow_succ]

variable (A : Lengths ω)
def start : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | n+1, (w,b) => start n w + if b then A.d n - A.d (n+1) else 0

def finish (n : ℕ) (w : Word n) := A.start n w + A.d n

lemma first (n : ℕ) : ∃ w, A.start n w = 0 := by
  induction n with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨w,e⟩ := ih
    exact ⟨(w,false),by simp [start,e]⟩

def ended (n : ℕ) (x : ℝ) := univ.filter (fun w : Word n => A.finish n w ≤ x)
def begun (n : ℕ) (x : ℝ) := univ.filter (fun w : Word n => A.start n w < x)

def lower (n : ℕ) (x : ℝ) := (A.ended n x).card * weight n
def upper (n : ℕ) (x : ℝ) := (A.begun n x).card * weight n

lemma brackets (n : ℕ) (x : ℝ) : A.lower n x ≤ A.upper n x := by
  apply mul_le_mul_of_nonneg_right _ (weight_pos n).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(lt_add_of_pos_right _ (A.pos n)).trans_le
    (mem_filter.mp hi).2⟩

lemma upper_one (n : ℕ) (x : ℝ) : A.upper n x ≤ 1 := by
  have v := card_le_univ (A.begun n x)
  rw [word_size] at v
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr v) (weight_pos n).le).trans_eq
    (by push_cast; exact weight_total n)

variable (s : Shape ω)
include s

lemma nested (w : Word n) (b : Bool) :
    A.start n w ≤ A.start (n+1) (w,b) ∧ A.finish (n+1) (w,b) ≤ A.finish n w := by
  cases b <;> simp only [start,finish,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith [A.half s n,A.pos (n+1)]

lemma start_nonneg (n : ℕ) (w : Word n) : 0 ≤ A.start n w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases w with ⟨w,b⟩
    exact (ih w).trans (A.nested s w b).1

lemma separated (n : ℕ) {u v : Word n} (e : u ≠ v) :
    A.finish n u ≤ A.start n v ∨ A.finish n v ≤ A.start n u := by
  induction n with
  | zero => exact (e rfl).elim
  | succ n ih =>
    rcases u with ⟨x,b⟩
    rcases v with ⟨y,c⟩
    by_cases w : x = y
    · subst y
      cases b <;> cases c
      · exact (e rfl).elim
      · left; simp only [finish,start,if_true,Bool.false_eq_true,if_false]; linarith [A.half s n]
      · right; simp only [finish,start,if_true,Bool.false_eq_true,if_false]; linarith [A.half s n]
      exact (e rfl).elim
    rcases ih w with g|g
    · exact Or.inl ((A.nested s x b).2.trans (g.trans (A.nested s y c).1))
    exact Or.inr ((A.nested s y c).2.trans (g.trans (A.nested s x b).1))

lemma lower_chain (x : ℝ) : Monotone (fun n => A.lower n x) := by
  apply monotone_nat_of_le_succ
  intro n
  have h : (A.ended n x ×ˢ (univ : Finset Bool)) ⊆ A.ended (n+1) x := by
    rintro ⟨w,b⟩ t
    exact mem_filter.mpr ⟨mem_univ _,(A.nested s w b).2.trans (mem_filter.mp (mem_product.mp t).1).2⟩
  have v := card_le_card h
  rw [card_product,card_univ,Fintype.card_bool] at v
  change A.lower n x ≤ A.lower (n+1) x
  rw [lower,lower,← weight_next n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v) (weight_pos _).le

lemma upper_chain (x : ℝ) : Antitone (fun n => A.upper n x) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : A.begun (n+1) x ⊆ (A.begun n x ×ˢ (univ : Finset Bool)) := by
    rintro ⟨w,b⟩ t
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(A.nested s w b).1.trans_lt
      (mem_filter.mp t).2⟩,mem_univ _⟩
  have v := card_le_card h
  rw [card_product,card_univ,Fintype.card_bool] at v
  change A.upper (n+1) x ≤ A.upper n x
  rw [upper,upper,← weight_next n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v) (weight_pos _).le

end
end Channel.Modulus.Lengths

