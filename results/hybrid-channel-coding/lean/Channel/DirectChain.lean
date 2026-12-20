import Channel.BoxFilling

/-! A second proof of overlap, entirely within the cubical cochain
complex on the source. It uses no tuple pullback. -/
namespace Channel.Cubical
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap
open scoped Classical
noncomputable section

abbrev Form (n r : ℕ) := Box n r → Bit

variable {n r k m : ℕ} {Y : Type} {S : Cells Y}
  {F G : Y → Form n r}

def diff (f : Form n r) := dual (grid n r) f

lemma diff_zero : diff (0 : Form n r) = 0 := by
  funext a
  exact dual_zero (fun _ _ => rfl)

lemma diff_add (f g : Form n r) : diff (f+g) = diff f + diff g := by
  funext a
  simp only [diff,dual,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

lemma diff_sum (T : Finset Y) (F : Y → Form n r) :
    diff (∑ y ∈ T, F y) = ∑ y ∈ T, diff (F y) := by
  funext a
  simp only [diff,Finset.sum_apply]
  rw [dual_sum (grid n r) (fun x y => F y x)]
  exact congrArg (fun g => dual (grid n r) g a) (funext fun x => Finset.sum_apply x T F)

lemma diff_square (f : Form n r) : diff (diff f) = 0 :=
  funext (dual_twice _ f)

lemma norm_sum (T : Finset Y) (F : Y → Form n r) (h : ℕ) :
    boxNorm n r h (∑ y ∈ T, F y) ≤ ∑ y ∈ T, boxNorm n r h (F y) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ((box_zero_iff _ _).mpr (by simp)).le
  | @insert y T b ih =>
    rw [sum_insert b,sum_insert b]
    exact (box_triangle _ _ _).trans (add_le_add le_rfl ih)

lemma const_vertex (f : Form n r) (h : ∀ a, (grid n r).dim a = 1 → diff f a = 0)
    (x z : Point n r) : f (vert x) = f (vert z) := by
  have t := primitive_law f z (vert x)
  rw [dual_low (vertex_iff.mp (vertex_mem x)),zero_add,baseBit,if_pos (vertex_mem x),mul_one] at t
  have e : primitive (dual (grid n r) f) z (vert x) = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases q : contract z (atom (vert x)) a = 0
    · rw [q,mul_zero]
    obtain ⟨b,u,v⟩ := contract_ne _ q
    have d : vert x = b := by simpa [atom] using v
    subst b
    have s := (pin z).one u
    rw [vertex_iff.mp (vertex_mem x)] at s
    rw [show dual (grid n r) f a = 0 from h a s.symm,zero_mul]
  have z' := e.symm.trans t
  have u := congrArg (· + f (vert z)) z'
  simpa only [add_assoc,cancel,add_zero,zero_add] using u.symm

structure Map (S : Cells Y) (F : Y → Form n r) : Prop where
  commute : ∀ y, diff (F y) = ∑ z ∈ S.up y, F z
  total : ∀ v, ∑ y ∈ S.base, F y (vert v) = 1

theorem of_chain {f : Box n r → Box m k → Bit} (c : Chain f) :
    Map (grid m k) (fun y a => f a y) := by
  refine ⟨fun y => ?_,fun v => ?_⟩
  · funext a
    rw [Finset.sum_apply]
    exact (congrFun (c.commutes a) y).symm
  exact (c.total (vert v)).trans (if_pos (vertex_mem v))

def correct (S : Cells Y) (F G : Y → Form n r) (y : Y) :=
  F y + diff (G y) + ∑ z ∈ S.up y, G z

lemma Map.corrected (p : Map S F) (e : ∀ y ∈ S.base, G y = 0) : Map S (correct S F G) := by
  have a (y : Y) : ∑ z ∈ S.up y, ∑ w ∈ S.up z, G w = 0 := by
    funext x
    simpa only [Finset.sum_apply,Pi.zero_apply] using S.square (fun z => G z x) y
  refine ⟨fun y => ?_,fun v => ?_⟩
  · simp only [correct,diff_add,diff_square,add_zero,p.commute y,diff_sum,sum_add_distrib,a]
  have u : ∑ y ∈ S.base, diff (G y) (vert v) = 0 :=
    sum_eq_zero fun y h => by rw [e y h,diff_zero]; rfl
  simp only [correct,Pi.add_apply,Finset.sum_apply,sum_add_distrib,p.total v,u,
    S.ends (fun z => G z (vert v)),add_zero]

end
end Channel.Cubical
