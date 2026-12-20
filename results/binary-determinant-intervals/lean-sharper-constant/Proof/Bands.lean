import Proof.Correlation

/-! Sliding a pair of signs onto reflected subintervals of a cycle.
All support arithmetic uses half-open intervals. -/
namespace BD.Seq
open Finset
noncomputable section

variable {N m q o : ℕ} [NeZero N] [NeZero (4*q)]

def Fits (p : Wave N) (s : ZMod N → Prop) : Prop :=
  ∀ x, (s x → unitSign (p x)) ∧ (¬s x → p x = 0)

def segment (o m : ℕ) (x : ZMod N) := o ≤ x.val ∧ x.val < o+m
def band (o m : ℕ) (x : ZMod N) := segment o m x ∨ segment o m (-1-x)
def bands (q m : ℕ) (x : ZMod (4*q)) := band 0 m x ∨ band (2*q) m x

omit [NeZero N] in
lemma band_symm (x : ZMod N) : band o m (-1-x) ↔ band o m x := by
  rw [band,sub_sub_cancel,band,or_comm]

lemma mirror_val (x : ZMod N) : (-1-x).val = N-1-x.val := by
  have v : (-1:ZMod N).val = N-1 := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact ZMod.val_neg_one n
  have p := x.val_lt
  rw [ZMod.val_sub (by omega),v]

lemma placed (a : Word m) (sa : ∀ i, unitSign (a i)) (room : o+m ≤ N) :
    Fits (move o (pad N a)) (segment o m) := by
  intro x
  have eq (i : Fin m) : (i.val:ZMod N) = x - (o:ZMod N) ↔ i.val+o = x.val := by
    rw [eq_sub_iff_add_eq,←Nat.cast_add]
    constructor
    · intro e
      have z := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (by omega)] at z
    intro e
    rw [e,ZMod.natCast_zmod_val]
  unfold move pad
  constructor
  · intro h
    unfold segment at h
    let i : Fin m := ⟨x.val-o,by omega⟩
    rw [Fintype.sum_eq_single i,if_pos ((eq i).mpr (by unfold i; simp; omega))]
    · exact sa i
    intro j ne
    rw [if_neg]
    intro t
    apply ne
    apply Fin.ext
    have := (eq j).mp t
    unfold i; simp; omega
  intro h
  apply sum_eq_zero
  intro i _
  rw [if_neg]
  intro t
  have := (eq i).mp t
  exact h (by unfold segment; omega)

lemma split_band {a b : Word m} (sa : ∀ i, unitSign (a i)) (sb : ∀ i, unitSign (b i))
    (disj : ∀ x : ZMod N, segment o m x → ¬segment o m (-1-x)) (room : o+m ≤ N) :
    Fits (move o (pad N a) + bar (move o (pad N b))) (band o m) ∧
    Fits (move o (pad N a) - bar (move o (pad N b))) (band o m) := by
  have ha := placed a sa room
  have hb := placed b sb room
  have h (x : ZMod N) :
      let u := move o (pad N a) x
      let v := bar (move o (pad N b)) x
      (band o m x → unitSign (u+v) ∧ unitSign (u-v)) ∧
      (¬band o m x → u+v=0 ∧ u-v=0) := by
    intro u v
    constructor
    · rintro (e|e)
      · have f : v = 0 := (hb _).2 (disj x e)
        simp only [f,add_zero,sub_zero,and_self]
        exact (ha _).1 e
      have f : u = 0 := (ha _).2 (fun g => disj x g e)
      have g : unitSign v := (hb _).1 e
      rcases g with t|t <;> norm_num [unitSign,f,t]
    intro e
    have f : u = 0 := (ha _).2 (fun z => e (Or.inl z))
    have g : v = 0 := (hb _).2 (fun z => e (Or.inr z))
    simp [f,g]
  exact ⟨fun x => ⟨fun e => ((h x).1 e).1,fun e => ((h x).2 e).1⟩,
    fun x => ⟨fun e => ((h x).1 e).2,fun e => ((h x).2 e).2⟩⟩

lemma quarter_arithmetic (room : o+m ≤ q) (x : ZMod (4*q)) :
    (segment o m x → ¬segment o m (-1-x)) ∧
    (segment (o+2*q) m x → ¬segment (o+2*q) m (-1-x)) ∧
    (band o m x → ¬bands q o x) ∧
    (band (o+2*q) m x → ¬(bands q o x ∨ band o m x)) ∧
    ((bands q o x ∨ band o m x) ∨ band (o+2*q) m x ↔ bands q (o+m) x) := by
  have := x.val_lt
  simp only [bands,band,segment,mirror_val]
  omega

lemma full_bands (x : ZMod (4*q)) : bands q q x := by
  have := x.val_lt
  simp only [bands,band,segment,mirror_val]
  omega

omit [NeZero (4*q)] in
lemma shifted (a b : Word m) :
    let U := move o (pad (4*q) a)
    let V := move o (pad (4*q) b)
    move ((2*q:ℕ):ZMod (4*q)) (U - bar V) =
      move (o+2*q : ℕ) (pad (4*q) a) - bar (move (o+2*q : ℕ) (pad (4*q) b)) := by
  intro U V
  have e : ((4*q:ℕ):ZMod (4*q)) = 0 := ZMod.natCast_self _
  push_cast at e
  ext x
  simp only [U,V,move,bar,Pi.sub_apply]
  push_cast
  rw [show x-2*q-o = x-(o+2*q : ZMod (4*q)) by ring]
  have eq : -1-(x-2*q)-(o:ZMod (4*q)) = -1-x-(o+2*q:ZMod (4*q)) := by
    calc
      _ = -1-x-(o+2*q:ZMod (4*q)) + 4*(q:ZMod (4*q)) := by ring
      _ = _ := by rw [e,add_zero]
  rw [eq]

end
end BD.Seq
