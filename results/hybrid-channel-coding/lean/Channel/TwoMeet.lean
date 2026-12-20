import Channel.InitialCost

/-! A cut separates ordinary vertices of a hypercube by at least
two flips. After complementing the second family this is two common
bits. Opposite coordinate sections still need two common bits.
For equal sections one further common bit is required. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def Two (x y : Vertex n) := ∃ i j, i ≠ j ∧ x i = y i ∧ x j = y j

def Meet (A B : Finset (Vertex n)) :=
  ∀ x ∈ A, ∀ y ∈ B, Two x y

lemma Two.comm (h : Two x y) : Two y x := by
  obtain ⟨i,j,e,u,v⟩ := h
  exact ⟨i,j,e,u.symm,v.symm⟩

lemma Meet.comm (h : Meet A B) : Meet B A :=
  fun _ b _ a => (h _ a _ b).comm

lemma Two.drop {i : Fin (n+1)} {b c : Bool} (v : b ≠ c)
    (h : Two (addBit i b x) (addBit i c y)) : Two x y := by
  obtain ⟨j,k,t,u,w⟩ := h
  have f : j ≠ i := by rintro rfl; simp [v] at u
  have g : k ≠ i := by rintro rfl; simp [v] at w
  obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq f
  obtain ⟨u',rfl⟩ := Fin.exists_succAbove_eq g
  simp only [bit_else] at u w
  exact ⟨z,u',fun a => t (congrArg i.succAbove a),u,w⟩

lemma Two.once {i : Fin (n+1)} {b c : Bool} (h : Two (addBit i b x) (addBit i c y)) :
    ∃ j, x j = y j := by
  obtain ⟨j,k,t,u,v⟩ := h
  by_cases f : j = i
  · subst j
    obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm t)
    exact ⟨z,by simpa only [bit_else] using v⟩
  obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq f
  exact ⟨z,by simpa only [bit_else] using u⟩

lemma Two.up (h : Two x y) (i : Fin (n+1)) (b c : Bool) :
    Two (addBit i b x) (addBit i c y) := by
  obtain ⟨j,k,t,u,v⟩ := h
  exact ⟨i.succAbove j,i.succAbove k,fun e => t (Fin.succAbove_right_injective e),
    by simpa only [bit_else] using u,by simpa only [bit_else] using v⟩

lemma Two.from_one (h : ∃ j, x j = y j) (i : Fin (n+1)) (b : Bool) :
    Two (addBit i b x) (addBit i b y) := by
  obtain ⟨j,t⟩ := h
  exact ⟨i.succAbove j,i,Fin.succAbove_ne _ _,by simpa only [bit_else] using t,by simp⟩

def slab (A : Finset (Vertex (n+1))) (i : Fin (n+1)) (b : Bool) :=
  univ.filter fun x => addBit i b x ∈ A

def join (i : Fin (n+1)) (S : Bool → Finset (Vertex n)) :=
  univ.filter fun z => cutBit i z ∈ S (z i)

variable {D E : Finset (Vertex (n+1))} {i : Fin (n+1)}

@[simp] lemma mem_slab {b : Bool} : x ∈ slab D i b ↔ addBit i b x ∈ D := by simp [slab]

@[simp] lemma slab_join (S : Bool → Finset (Vertex n)) (b : Bool) :
    slab (join i S) i b = S b := by ext; simp [join]

@[simp] lemma join_slab (D : Finset (Vertex (n+1))) (i : Fin (n+1)) :
    join i (slab D i) = D := by ext; simp [join]

lemma Meet.opposite (g : Meet D E) (i : Fin (n+1)) (b : Bool) :
    Meet (slab D i b) (slab E i (!b)) :=
  fun _ x _ y => Two.drop (by simp) (g _ (mem_slab.mp x) _ (mem_slab.mp y))

lemma Meet.joined (g : Meet D E) {S T : Bool → Finset (Vertex n)}
    (a : ∀ b, Initial (S b)) (b : ∀ b, Initial (T b))
    (p : ∀ b, (S b).card = (slab D i b).card)
    (q : ∀ b, (T b).card = (slab E i b).card)
    (h : ∀ b, Meet (S b) (T (!b))) :
    Meet (join i S) (join i T) := by
  intro x hx y hy
  have u := (mem_filter.mp hx).2
  have v := (mem_filter.mp hy).2
  have r : Two (addBit i (x i) (cutBit i x)) (addBit i (y i) (cutBit i y)) := by
    by_cases f : y i = x i
    · rw [f] at v ⊢
      exact Two.from_one ((a _).one_meets (b _) (p _) (q _)
        (fun _ x _ y => (g _ (mem_slab.mp x) _ (mem_slab.mp y)).once) _ u _ v) _ _
    have c := Bool.eq_not_iff.mpr f
    rw [c] at v
    exact (h _ _ u _ v).up _ _ _
  simpa only [add_cut] using r

end
end Channel.Harper
