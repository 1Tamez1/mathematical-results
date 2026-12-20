import Constants.LogPrice
import Proof.Distance

/-! Block certificates for finding a Hadamard order just below
each input in a finite range. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

variable {a b c d i : ℕ}

def Mesh (a b k : ℕ) :=
  ∀ x : ℕ, a ≤ x → x < b → ∃ h ≤ x, 0 < h ∧ Order h ∧ x ≤ h+k

lemma Mesh.step (p : 0 < a) (o : Order a) (h : b ≤ a+k+1) : Mesh a b k :=
  fun x lo hi => ⟨a,lo,p,o,by omega⟩

lemma Mesh.chain (ab : Mesh a b k) (bc : Mesh b c k) : Mesh a c k := by
  intro x lo hi
  by_cases e : x < b
  · exact ab x lo e
  exact bc x (by omega) hi

def Flat (a b : ℕ) (u : ℝ) :=
  ∀ m : ℕ, a ≤ m+1 → m+1 < b →
    log (BD.H m) - log (M m) ≤ u*(log ((m:ℝ)+1))^2

lemma Mesh.flat {u : ℝ} (test : Mesh a b k) (p : 100+k ≤ a) (pos : 0 ≤ u)
    (lo : 0 ≤ Flex.low8 a i) (e : 0.75*(k:ℝ) ≤ u*(Flex.low8 a i)^2) :
    Flat a b u := by
  intro m l r
  obtain ⟨h,hh,ph,ord,le⟩ := test (m+1) l r
  have he : h-1+1 = h := by omega
  have ho : HadamardOrder (h-1+1) := he.symm ▸ normalized_to_order ord
  apply (near_hadamard ho (by omega) (by omega : h-1≤m)).trans
  apply le_trans _ (e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo
    ((Flex.low8_ok i (show 0<a by omega)).trans (log_le_log (by exact_mod_cast (show 0<a by omega))
      (by exact_mod_cast l : (a:ℝ) ≤ m+1))) _) pos))
  have g : (m:ℝ) ≤ (↑(h-1:ℕ):ℝ)+k := by exact_mod_cast (show m ≤ h-1+k by omega)
  linarith

lemma Flat.chain {u : ℝ} (ab : Flat a b u) (bc : Flat b c u) : Flat a c u := by
  intro m l h
  by_cases e : m+1 < b
  · exact ab m l e
  exact bc m (by omega) h

lemma Mesh.short (test : Mesh a b k) (l : a ≤ m+1) (r : m+1 < b) :
    log (BD.H m) - log (M m) ≤ 2*(k:ℝ) := by
  obtain ⟨h,hh,ph,ord,le⟩ := test (m+1) l r
  rw [signGap_eq]
  have z : ((↑(m+1:ℕ)):ℝ) ≤ (h:ℝ)+k := by exact_mod_cast le
  linarith only [z,signGap_distance (normalized_to_order ord) ph hh]

end
end BD.Optim.Minors
