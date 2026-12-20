import Channel.Cyclic
import Channel.SeedSchedule

/-! Arrange PM places in consecutive blocks of M, one per seed.
Fill them cyclically by the digital bin numbers. No bin repeats within
a block, and each occurs in at least P-b blocks. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Digital Finset
open scoped Classical Fin.NatCast
noncomputable section

variable {B P M b r k : ℕ} [NeZero B] {L ε δ : ℝ}

def offset (B M : ℕ) [NeZero B] (i : Fin P) : Fin B := -↑(i.val*M)

lemma wrap (a : 0 < M) (v : M ≤ B) (j : Fin B) (t : ℕ) (i : Fin P)
    (h : i.val = (t*B+j.val)/M) :
    (offset B M i + j).val = (t*B+j.val)%M := by
  let z := t*B+j.val
  have g : z%M + i.val*M = t*B+j.val := by
    rw [h,Nat.mul_comm _ M]
    exact Nat.mod_add_div z M
  have m : (↑(z%M):Fin B) + ↑(i.val*M) = j := by
    have h0 : (↑(t*B) : Fin B) = 0 := Fin.ext (by simp [Fin.val_natCast])
    rw [← Nat.cast_add,g,Nat.cast_add,h0,zero_add,Fin.cast_val_eq_self]
  have e : offset B M i + j = ↑(z%M) := by
    rw [offset,← sub_eq_neg_add,sub_eq_iff_eq_add]
    exact m.symm
  rw [e,Fin.val_natCast,Nat.mod_eq_of_lt ((Nat.mod_lt z a).trans_le v)]

lemma rotations (a : 0 < M) (v : M ≤ B) (j : Fin B)
    (q : (P-b)*B ≤ P*M) :
    (univ.filter (fun i : Fin P => ¬(offset B M i + j).val < M)).card ≤ b := by
  let f (z : Fin (P-b)) : Fin P :=
    ⟨(z.val*B+j.val)/M,(Nat.div_lt_iff_lt_mul a).mpr
      (calc
        _ < (z.val+1)*B := by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left j.isLt _
        _ ≤ _ := (Nat.mul_le_mul_right _ z.isLt).trans q)⟩
  have w (z : Fin (P-b)) := wrap a v j z.val (f z) rfl
  have g : Function.Injective f := by
    intro x y e
    have d := Nat.mod_add_div (x.val*B+j.val) M
    have r := Nat.mod_add_div (y.val*B+j.val) M
    have u : (x.val*B+j.val)/M = (y.val*B+j.val)/M := congrArg Fin.val e
    rw [← w x,u,e] at d
    rw [← w y] at r
    have z := Nat.add_right_cancel (d.symm.trans r)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos B) z)
  have y := card_le_card_of_injOn f (s:=univ)
    (t:=univ.filter (fun i : Fin P => (offset B M i + j).val < M))
    (fun z _ => mem_filter.mpr ⟨mem_univ _,(w z).trans_lt (Nat.mod_lt _ a)⟩) g.injOn
  have e := filter_card_add_filter_neg_card_eq_card (s:=univ)
    (fun i : Fin P => (offset B M i + j).val < M)
  rw [card_univ,Fintype.card_fin] at y e
  omega

lemma circle (k : ℕ) (δ : ℝ) (l : 0 ≤ L) (a : 0 < M) (v : M ≤ B)
    {f : Vec r → Fin B} {g : Fin B → Vec r} (h : Measurable f)
    (t : ∀ x, Cube x → Within ε x (g (f x))) (q : (P-b)*B ≤ P*M) :
    Family r k P M b L ε δ := by
  let E (i : Fin P) := {x | ¬ (offset B M i+f x).val < M}
  refine ⟨fun i => Digital.shift k l a v f g (offset B M i),E,
    fun i => ⟨?_,?_⟩,?_,?_,?_⟩
  · exact (show Measurable (fun j => squeeze a (offset B M i+j)) from Measurable.of_discrete).comp h
  · exact (show Measurable (fun j => g (Fin.castLE v j - offset B M i))
      from Measurable.of_discrete).comp measurable_fst
  · intro i
    exact h (show MeasurableSet {j | ¬ (offset B M i+j).val < M} from .of_discrete)
  · intro i x hx hx' _ _
    have z : (offset B M i+f x).val < M := not_not.mp hx'
    change Within ε x (g (Fin.castLE v (squeeze a (offset B M i+f x)) - offset B M i))
    rw [cast_squeeze _ _ _ z,add_sub_cancel_left]
    exact t x hx
  intro x _
  refine (card_le_card ?_).trans (rotations a v (f x) q)
  intro i hi
  simp only [mem_filter,E,Set.mem_setOf_eq] at hi ⊢
  exact hi

end
end Channel.Seed
