import Proof.Design

/-! From k complementary pairs of total length q to an array of
order 4^k whose cyclic autocorrelation is a single spike. -/
namespace BD.Seq
open Finset
open scoped Classical
noncomputable section

inductive Pieces : ℕ → ℕ → Prop
  | empty : Pieces 0 0
  | add {o m k : ℕ} : Pieces o k → Golay m → Pieces (o+m) (k+1)

variable {o m q k : ℕ} [NeZero (4*q)]

def spike (q n : ℕ) : Wave (4*q) := fun d => if d=0 then 4*(n:ℤ) else 0

def ArrayExists (q n k : ℕ) [NeZero (4*q)] : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (F : ArrayOn X (4*q)),
    Fintype.card X = 4^k ∧ Design F (bands q n) (spike q n)

lemma first_array (q : ℕ) [NeZero (4*q)] : ArrayExists q 0 0 := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ _ => 0,by simp,fun _ _ => rfl,?_,?_⟩
  · intro i x
    have e : ¬ bands q 0 x := by simp [bands,band,segment]
    exact ⟨fun h => (e h).elim,fun _ _ => rfl⟩
  intro i j d
  simp [corr,spike]

theorem next_array (v : ArrayExists q o k) (h : Golay m) (room : o+m ≤ q) :
    ArrayExists q (o+m) (k+1) := by
  obtain ⟨X,f,g,F,sz,d⟩ := v
  obtain ⟨a,b,sa,sb,ab⟩ := golay_corr h (4*q)
  let U := move o (pad (4*q) a)
  let V := move o (pad (4*q) b)
  let P := U + bar V
  let Q := move ((2*q:ℕ):ZMod (4*q)) (U - bar V)
  have ps : Fits P (band o m) := (split_band sa sb
    (fun x => (quarter_arithmetic room x).1) (by omega)).1
  have qs : Fits Q (band (o+2*q) m) := by
    unfold Q U V
    rw [shifted (q:=q) (o:=o) a b]
    exact (split_band sa sb (fun x => (quarter_arithmetic room x).2.1) (by omega)).2
  have p := d.extend ps (fun x => band_symm x)
    (fun x => (quarter_arithmetic room x).2.2.1)
  have z := p.extend qs (fun x => band_symm x)
    (fun x => (quarter_arithmetic room x).2.2.2.1)
  refine ⟨(X ⊕ X) ⊕ (X ⊕ X),inferInstance,inferInstance,enlarge (enlarge F P) Q,?_,?_⟩
  · simp only [Fintype.card_sum,sz,pow_succ]; omega
  have S : (fun x => (bands q o x ∨ band o m x) ∨ band (o+2*q) m x) = bands q (o+m) :=
    funext fun x => propext (quarter_arithmetic room x).2.2.2.2
  have e : (fun t => spike q o t + corr P P t + corr Q Q t) = spike q (o+m) := by
    ext t
    change spike q o t + corr (U+bar V) (U+bar V) t +
      corr (move _ (U-bar V)) (move _ (U-bar V)) t = spike q (o+m) t
    rw [add_assoc,corr_move,corr_add_sub,corr_bar]
    unfold U V
    rw [corr_move,corr_move,ab]
    by_cases b : t=0 <;> simp [spike,b]
    ring
  rw [← S,← e]
  exact z

theorem Pieces.array (a : Pieces o k) (room : o ≤ q) : ArrayExists q o k := by
  induction a with
  | empty => exact first_array _
  | add _ h ih => exact next_array (ih (by omega)) h room

end
end BD.Seq
