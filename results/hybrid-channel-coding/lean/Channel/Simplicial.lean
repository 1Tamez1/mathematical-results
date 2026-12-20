import Channel.ScalarCut

/-! The simplicial order on vertices of the Boolean cube, with a
one bit preferred at the first differing index for equal weights.
Complement reverses this order, and deleting a shared bit preserves it. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

abbrev Vertex (n : ℕ) := Fin n → Bool

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def wt (x : Vertex n) := ∑ i, (x i).toNat

def flip (x : Vertex n) : Vertex n := fun i => !(x i)

def Leads (x y : Vertex n) := ∃ i, x i = true ∧ y i = false ∧ ∀ j, j < i → x j = y j

def Earlier (x y : Vertex n) := wt x < wt y ∨ wt x = wt y ∧ Leads x y

def Initial (A : Finset (Vertex n)) :=
  ∀ ⦃x y⦄, Earlier x y → y ∈ A → x ∈ A

def rank (x : Vertex n) := (univ.filter fun y => Earlier y x).card

lemma Leads.trans (a : Leads x y) (b : Leads y z) : Leads x z := by
  obtain ⟨i,u,v,w⟩ := a
  obtain ⟨j,r,s,t⟩ := b
  rcases lt_trichotomy i j with g|g|g
  · exact ⟨i,u,(t i g).symm.trans v,fun k h => (w k h).trans (t k (h.trans g))⟩
  · subst j
    simp [v] at r
  exact ⟨j,(w j g).trans r,s,fun k h => (w k (h.trans g)).trans (t k h)⟩

lemma Earlier.trans (a : Earlier x y) (b : Earlier y z) : Earlier x z := by
  rcases a with a|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩
  · exact .inl (a.trans b)
  · exact .inl (a.trans_eq b)
  · exact .inl (a.trans_lt b)
  exact .inr ⟨a.trans b,p.trans q⟩

lemma Earlier.ne (a : Earlier x y) : x ≠ y := by
  rintro rfl
  rcases a with a|⟨_,i,h,g,_⟩
  · exact (lt_irrefl _ a)
  simp [g] at h

lemma Earlier.tri (x y : Vertex n) : Earlier x y ∨ x = y ∨ Earlier y x := by
  by_cases t : x = y
  · exact .inr (.inl t)
  have ex : (univ.filter fun i => x i ≠ y i).Nonempty := by
    obtain ⟨i,u⟩ := Function.ne_iff.mp t
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  obtain ⟨i,hi,h⟩ := exists_min_image _ id ex
  have g : ∀ j, j < i → x j = y j :=
    fun j b => by_contra fun a => b.not_ge (h j (mem_filter.mpr ⟨mem_univ _,a⟩))
  have p := (mem_filter.mp hi).2
  rcases lt_trichotomy (wt x) (wt y) with q|q|q
  · exact .inl (.inl q)
  · cases b : x i
    · exact .inr (.inr (.inr ⟨q.symm,i,by cases v : y i <;> simp_all,
        b,fun j h => (g j h).symm⟩))
    exact .inl (.inr ⟨q,i,b,by cases v : y i <;> simp_all,g⟩)
  exact .inr (.inr (.inl q))

lemma Earlier.rank_lt (a : Earlier x y) : rank x < rank y := by
  apply card_lt_card
  constructor
  · intro z b
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp b).2.trans a)⟩
  intro t
  exact (mem_filter.mp (t (mem_filter.mpr ⟨mem_univ _,a⟩))).2.ne rfl

@[simp] lemma flip_flip (x : Vertex n) : flip (flip x) = x := by
  funext i
  simp [flip]

lemma flip_injective : Function.Injective (flip (n:=n)) :=
  (show Function.LeftInverse flip (flip (n:=n)) from flip_flip).injective

lemma wt_flip (x : Vertex n) : wt x + wt (flip x) = n := by
  unfold wt
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
        apply sum_congr rfl
        intro i _
        cases v : x i <;> simp [flip,v]
    _ = _ := by simp

lemma Earlier.flip_order (a : Earlier x y) : Earlier (flip y) (flip x) := by
  have g := wt_flip x
  have h := wt_flip y
  rcases a with v|⟨v,i,u,e,f⟩
  · exact .inl (by omega)
  exact .inr ⟨by omega,i,by simp [flip,e],by simp [flip,u],fun j p => by simp [flip,f j p]⟩

def addBit (i : Fin (n+1)) (b : Bool) (x : Vertex n) : Vertex (n+1) :=
  Fin.insertNth (α:=fun _ => Bool) i b x

@[simp] lemma bit_here (i : Fin (n+1)) (b : Bool) (x : Vertex n) : addBit i b x i = b :=
  Fin.insertNth_apply_same (α:=fun _ => Bool) i b x

@[simp] lemma bit_else (i : Fin (n+1)) (b : Bool) (x : Vertex n) (j : Fin n) :
    addBit i b x (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove (α:=fun _ => Bool) i b x j

def cutBit (i : Fin (n+1)) (z : Vertex (n+1)) : Vertex n := fun j => z (i.succAbove j)

@[simp] lemma add_cut (i : Fin (n+1)) (x : Vertex (n+1)) :
    addBit i (x i) (cutBit i x) = x := Fin.insertNth_self_removeNth _ _

@[simp] lemma cut_add (i : Fin (n+1)) (b : Bool) (x : Vertex n) :
    cutBit i (addBit i b x) = x := by funext j; exact bit_else _ _ _ _

lemma wt_add (i : Fin (n+1)) (b : Bool) (x : Vertex n) :
    wt (addBit i b x) = b.toNat + wt x := by
  unfold wt
  rw [Fin.sum_univ_succAbove _ i]
  simp only [bit_here,bit_else]

lemma Earlier.add (a : Earlier x y) (i : Fin (n+1)) (b : Bool) :
    Earlier (addBit i b x) (addBit i b y) := by
  unfold Earlier
  rw [wt_add,wt_add]
  rcases a with a|⟨a,j,u,v,w⟩
  · exact .inl (by omega)
  refine .inr ⟨by omega,i.succAbove j,by simpa using u,by simpa using v,fun k h => ?_⟩
  by_cases q : k = i
  · simp [q]
  obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq q
  simp only [bit_else,w m ((Fin.strictMono_succAbove _).lt_iff_lt.mp h)]

lemma Earlier.cut {v w : Vertex (n+1)} (a : Earlier v w)
    {i : Fin (n+1)} (b : v i = w i) : Earlier (cutBit i v) (cutBit i w) := by
  rcases Earlier.tri (cutBit i v) (cutBit i w) with q|q|q
  · exact q
  · have u := congrArg (addBit i (w i)) q
    rw [← b,add_cut,b,add_cut] at u
    exact (a.ne u).elim
  have u := q.add i (w i)
  rw [add_cut,← b,add_cut] at u
  exact ((a.trans u).ne rfl).elim

end
end Channel.Harper
