import Presentation.SlotProjection

/-! All-point recovery by projection and a digital residue, without
extra failure probability or any randomization. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def uniformCandidates (n k m : ℕ) (δ : ℝ)
    (s : ShortTag n k m δ) (a : Fin k → ℤ) (x : Vector (k+m)) :=
  Cube x ∧ simpleTag n k m δ x = s ∧
  ∃ z, Within δ (project k m x) z ∧ reading δ z = a

def uniformTable (n k m : ℕ) (δ : ℝ) (s : ShortTag n k m δ)
    (a : Fin k → ℤ) : Vector (k+m) :=
  if v : ∃ x, uniformCandidates n k m δ s a x then Classical.choose v else 0

def flatCode (n k m : ℕ) (δ : ℝ) (u : 1 ≤ L) :
    RealCode (k+m) k (flatCount n k m δ) L where
  analog := project k m
  digital := fun x => Fintype.equivFinOfCardEq (tag_number n k m δ) (simpleTag n k m δ x)
  decode := fun p z => uniformTable n k m δ
    ((Fintype.equivFinOfCardEq (tag_number n k m δ)).symm p) (reading δ z)
  bounded := fun v i => v (i.castAdd m)
  lip := by
    intro x y t _ _ p q i
    have e := le_mul_of_one_le_left p u
    exact ⟨(q _).1.trans (add_le_add le_rfl e),(q _).2.trans (add_le_add le_rfl e)⟩

theorem flat_success (k m : ℕ) (d : 0 < δ) (a : 1 ≤ n*ε) (p : 0 < n) (u : 1 ≤ L) :
    Entire (flatCode n k m δ u) ε δ := by
  intro x v z e
  have t : Within δ (project k m x) z := e
  have q : ∃ y, uniformCandidates n k m δ (simpleTag n k m δ x) (reading δ z) y :=
    ⟨x,v,rfl,z,t,rfl⟩
  have s := Classical.choose_spec q
  obtain ⟨w,g,y,f,b⟩ := s
  have h := simple_match v w g.symm (reading_matches d (by linarith : 3*δ < 4*δ) t f b.symm)
  simp only [flatCode,Equiv.symm_apply_apply,uniformTable,dif_pos q]
  exact close_of_coarse v w h a p

lemma Entire.shared {M : ℕ} {p : ℝ} {C : RealCode r k M L}
    (v : Entire C ε δ) (d : 0 ≤ p) (P : ℕ) :
    Public ε δ p (fun _ : Fin P => C) := by
  intro x t
  simp only [v x t,not_true_eq_false,filter_false,card_empty,Nat.cast_zero]
  positivity

end
end Presentation.Mesh
