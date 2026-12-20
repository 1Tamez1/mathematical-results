import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.Perm.Basic

/-! An augmented simplicial coboundary on ordered lists, over two elements.
No infrastructure about singular homology or triangulations is assumed. -/
namespace Presentation.Antipode
noncomputable section
open scoped Classical
variable {X Y : Type*}

abbrev Bit := ZMod 2
abbrev Co (X : Type*) := List X → Bit

def cone (x : X) (f : Co X) : Co X := fun s => f (x :: s)

def cob : Co X → Co X
  | _, [] => 0
  | f, x :: s => f s + cob (cone x f) s

lemma cob_head (x : X) (f : Co X) :
    cone x (cob f) = f + cob (cone x f) := by
  ext s
  rw [Pi.add_apply,cone,cob]

lemma cob_zero : cob (0 : Co X) = 0 := by
  ext s
  induction s with
  | nil => simp [cob]
  | cons x s ih =>
    rw [cob,show cone x (0 : Co X) = 0 from rfl,ih]
    simp

lemma cob_add (f g : Co X) : cob (f+g) = cob f + cob g := by
  ext s
  induction s generalizing f g with
  | nil => simp [cob]
  | cons x s ih =>
    rw [Pi.add_apply,cob,cob,cob,show cone x (f+g) = cone x f + cone x g from rfl,
      ih,Pi.add_apply,Pi.add_apply]
    ac_rfl

lemma cob_twice (f : Co X) : cob (cob f) = 0 := by
  ext s
  induction s generalizing f with
  | nil => simp [cob]
  | cons x s ih =>
    rw [cob,cob_head,cob_add,Pi.add_apply,ih,Pi.zero_apply,add_zero,CharTwo.add_self_eq_zero]
    rfl

def pull (p : X → Y) (f : Co Y) : Co X := fun s => f (s.map p)

lemma pull_cob (p : X → Y) (f : Co Y) : pull p (cob f) = cob (pull p f) := by
  ext s
  induction s generalizing f with
  | nil => simp [pull,cob]
  | cons x s ih =>
    rw [cob,show cone x (pull p f) = pull p (cone (p x) f) from rfl,← ih]
    simp only [pull,List.map_cons,cob]

lemma cob_local {s : List X} {f g : Co X}
    (h : ∀ t : List X, t.Sublist s → t.length + 1 = s.length → f t = g t) :
    cob f s = cob g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons x s ih =>
    rw [cob,cob,h s (List.Sublist.refl s |>.cons x) rfl]
    congr 1
    exact ih fun t u e => h _ (u.cons₂ x) (by simp [e])

lemma cob_vanish {s : List X} {f : Co X}
    (h : ∀ t : List X, t.Sublist s → t.length + 1 = s.length → f t = 0) :
    cob f s = 0 := (cob_local (g:=0) h).trans (by rw [cob_zero]; rfl)

def Sym (f : Co X) := ∀ {s t : List X}, s.Perm t → f s = f t

lemma Sym.head {f : Co X} (h : Sym f) (x : X) : Sym (cone x f) :=
  fun e => h (e.cons x)

lemma Sym.delta {f : Co X} (h : Sym f) : Sym (cob f) := by
  intro s t v
  induction v generalizing f with
  | nil => rfl
  | cons x v ih => rw [cob,cob,h v,ih (h.head x)]
  | swap x y s =>
    have u : cone x (cone y f) = cone y (cone x f) :=
      funext fun _ => h (List.Perm.swap x y _)
    rw [cob,cob,cob,cob,u]
    simp only [cone]
    ac_rfl
  | trans _ _ ih jh => exact (ih h).trans (jh h)

def Deg (f : Co X) := ∀ x : X, ∀ t : List X, f (x :: x :: t) = 0

lemma Deg.delta {f : Co X} (h : Deg f) : Deg (cob f) := by
  intro x t
  have a : cone x (cone x f) = 0 := funext (h x)
  simp only [cob,a,cob_zero,Pi.zero_apply,add_zero,cone,CharTwo.add_self_eq_zero]

lemma Deg.zero {f : Co X} (h : Deg f) (p : Sym f) {s : List X} (u : ¬s.Nodup) :
    f s = 0 := by
  have e : ∃ x l, s.Perm (x::x::l) := by
    clear h p
    induction s with
    | nil => exact (u List.nodup_nil).elim
    | cons x s ih =>
      by_cases a : x ∈ s
      · exact ⟨x,_,(List.perm_cons_erase a).cons x⟩
      obtain ⟨y,l,b⟩ := ih (fun v => u (v.cons a))
      exact ⟨y,x::l,(b.cons x).trans ((List.Perm.swap y x _).trans
        ((List.Perm.swap y x l).cons y))⟩
  obtain ⟨x,l,b⟩ := e
  exact (p b).trans (h x l)

end
end Presentation.Antipode
