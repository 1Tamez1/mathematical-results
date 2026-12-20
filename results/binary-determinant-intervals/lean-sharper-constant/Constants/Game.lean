import Constants.Skew

/-! Legal paired borders. Each comes with a consecutive safe set of
corners. With a digit bank we may demand an explicit gain in bits. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {d e T L Z G J N C R H : ℕ}

structure Rule where
  T : ℕ
  Z : ℕ
  L : ℕ
  bonus : ℕ
deriving Repr, DecidableEq

def bits : Rule := ⟨2,1,0,0⟩
def Rule.cost (r : Rule) := 1+2*r.L
def Rule.loss (r : Rule) := if r.L = 0 then 1 else 0

def Room (T L J : ℕ) :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}, Binary A →
    ∀ x y : X → Fin T, ∀ z : ℤ, |z| ≤ J → Issued (adjoin A (lineBox x) (lineBox y) z) L

lemma centered_room (code : Codec H L) (ph : 0 < H) (sc : T/2 ≤ H) : Room T L (2*H*H) := by
  intro X fi de A b x y z hz
  have g (a : Fin T) : |digitAt a| ≤ (H:ℤ) := (digitAt_bound _).trans (by exact_mod_cast sc)
  exact issue_pair b code ph (fun j => g (x j)) (fun j => g (y j)) (by exact_mod_cast hz)

lemma skew_room (code : Skew H L) (ph : 0 < H) (sc : T ≤ 2*H+2) :
    Room T L (2*H*(H+1)) := by
  intro X fi de A b x y z hz
  have g (a : Fin T) : -(H:ℤ)-1 ≤ digitAt a ∧ digitAt a ≤ H := by
    have := a.isLt
    unfold digitAt shift;split <;> omega
  exact skew_pair b code ph (fun j => g (x j)) (fun j => g (y j)) (by exact_mod_cast hz)

def Legal (r : Rule) :=
  r = bits ∨ (0 < r.T ∧ 0 < r.Z ∧ 0 < r.L ∧
    ∃ J, Room r.T r.L J ∧ 2^r.bonus+r.Z ≤ J+1)

variable {r : Rule}

lemma Legal.Tpos (h : Legal r) : 0 < r.T := by
  rcases h with rfl|e
  · decide
  exact e.1

lemma Legal.Zpos (h : Legal r) : 0 < r.Z := by
  rcases h with rfl|e
  · decide
  exact e.2.1

lemma free_sign (D W : ℤ) (G Z : ℕ) :
    ∃ f : Fin Z → ℤ, Scatters f ∧ ∀ j, |f j| < (2:ℤ)^G+Z ∧
      (2:ℤ)^G*|D| ≤ |W+f j*D| := by
  let s : ℤ := if 0 ≤ W*D then 1 else -1
  have pos : 0 ≤ s*(W*D) := by unfold s;split <;> linarith
  let f (i : Fin Z) := s*((2:ℤ)^G+i.val)
  have size (i : Fin Z) : |f i| = (2:ℤ)^G+i.val := by
    unfold f;rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^G+i.val)]
    unfold s;split <;> simp
  refine ⟨f,?_,fun i => ⟨by rw [size];have := i.isLt;omega,?_⟩⟩
  · intro p i j
    unfold f s
    split <;> simp
  have t : 0 ≤ W * (f i*D) := by
    unfold f;convert mul_nonneg pos (by positivity : 0 ≤ (2:ℤ)^G+i.val) using 1;ring
  apply le_trans (b:=|f i*D|)
  · rw [abs_mul,size]
    exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs];linarith only [t,sq_nonneg W]

abbrev Seed (X : Type) (r : Rule) := (X → Fin r.T) × (X → Fin r.T)

def move (A : Matrix X X ℤ) {r : Rule} (w : Seed X r) (z : ℤ) :=
  adjoin A (lineBox w.1) (lineBox w.2) z

theorem offer (h : Legal r) (b : Binary A) (w : Seed X r) :
    ∃ f : Fin r.Z → ℤ, Scatters f ∧ ∀ i,
      Issued (move A (r:=r) w (f i)) r.L ∧
      (2:ℤ)^r.bonus*|A.det| ≤ (2:ℤ)^r.loss*|(move A (r:=r) w (f i)).det| := by
  rcases h with rfl|⟨pt,pz,pl,J,code,hg⟩
  · obtain ⟨z,bit,t⟩ := choose_corner A (lineBox w.1) (lineBox w.2)
    refine ⟨fun _ => z,?_,fun i => ⟨issue_simple (box_label b (Or.inl rfl) bit),?_⟩⟩
    · intro p i j _
      have : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
      rw [this]
    simpa [bits,Rule.loss,move] using t
  obtain ⟨f,scatter,y⟩ := free_sign A.det (move A (r:=r) w 0).det r.bonus r.Z
  refine ⟨f,scatter,fun i => ⟨?_,?_⟩⟩
  · have z : (2:ℤ)^r.bonus+r.Z ≤ J+1 := by exact_mod_cast hg
    exact code b w.1 w.2 _ (by have := (y i).1;omega)
  rw [Rule.loss,if_neg pl.ne',pow_zero,one_mul,move,big_corner]
  exact (y i).2

end
end BD.Optim.Flex
