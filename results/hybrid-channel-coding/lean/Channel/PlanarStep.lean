import Channel.VolumePacking

/-! A parity certificate of separation in the plane. For a pair of
short steps whose four endpoint pairs stay far apart there is a common
strict comparison in one axis. The other comparison uses lexicographic
ties. The resulting identity is additive on joining steps. -/
namespace Channel.Planar
open Presentation.Mesh Presentation.Antipode
noncomputable section

abbrev Pt := Vec 2

def X (a b : Pt) : Bit := if a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1 then 1 else 0
def Y (a b : Pt) : Bit := if a 1 < b 1 ∨ a 1 = b 1 ∧ a 0 < b 0 then 1 else 0

def ray (a b c : Pt) := (X a c + X b c)*Y a c

def relation (a b c d : Pt) (f g : Pt → Bit) : Prop :=
  f c+f d+g a+g b+X a c+X a d+X b c+X b d = 0

variable {a b c d : Pt} {δ : ℝ}

lemma oppositeX (e : a ≠ b) : X b a = 1 + X a b := by
  unfold X
  split <;> split
  · exfalso
    rename_i u v
    rcases u with h|⟨h,i⟩ <;> rcases v with g|⟨g,j⟩ <;> linarith
  · decide
  · decide
  exfalso
  rename_i u v
  push_neg at u v
  apply e
  have g : a 0 = b 0 := le_antisymm u.1 v.1
  funext i
  fin_cases i
  · exact g
  exact le_antisymm (u.2 g.symm) (v.2 g)

lemma oppositeY (e : a ≠ b) : Y b a = 1 + Y a b := by
  unfold Y
  split <;> split
  · exfalso
    rename_i u v
    rcases u with h|⟨h,i⟩ <;> rcases v with g|⟨g,j⟩ <;> linarith
  · decide
  · decide
  exfalso
  rename_i u v
  push_neg at u v
  apply e
  have g : a 1 = b 1 := le_antisymm u.1 v.1
  funext i
  fin_cases i
  · exact le_antisymm (u.2 g.symm) (v.2 g)
  exact g

lemma separate_axis (u : Within δ a b) (v : Within δ c d)
    (e : ¬ Within (2*δ) a c) :
    (X a c = X a d ∧ X a c = X b c ∧ X a c = X b d) ∨
    (Y a c = Y a d ∧ Y a c = Y b c ∧ Y a c = Y b d) := by
  have p := not_forall.mp e
  obtain ⟨i,h⟩ := p
  have j := u i
  have k := v i
  have t : (a i < c i ∧ a i < d i ∧ b i < c i ∧ b i < d i) ∨
      (c i < a i ∧ d i < a i ∧ c i < b i ∧ d i < b i) := by
    rcases j with ⟨j,l⟩
    rcases k with ⟨k,s⟩
    rcases not_and_or.mp h with h|h
    · right
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    left
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  fin_cases i
  · left
    change (a 0 < c 0 ∧ a 0 < d 0 ∧ b 0 < c 0 ∧ b 0 < d 0) ∨
      (c 0 < a 0 ∧ d 0 < a 0 ∧ c 0 < b 0 ∧ d 0 < b 0) at t
    rcases t with ⟨g,h,w,z⟩|⟨g,h,w,z⟩
    · simp [X,g,h,w,z]
    simp [X,g.not_gt,h.not_gt,w.not_gt,z.not_gt,g.ne',h.ne',w.ne',z.ne']
  right
  change (a 1 < c 1 ∧ a 1 < d 1 ∧ b 1 < c 1 ∧ b 1 < d 1) ∨
    (c 1 < a 1 ∧ d 1 < a 1 ∧ c 1 < b 1 ∧ d 1 < b 1) at t
  rcases t with ⟨g,h,w,z⟩|⟨g,h,w,z⟩
  · simp [Y,g,h,w,z]
  simp [Y,g.not_gt,h.not_gt,w.not_gt,z.not_gt,g.ne',h.ne',w.ne',z.ne']

lemma step (u : Within δ a b) (v : Within δ c d)
    (e : ¬ Within (2*δ) a c) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    relation a b c d (ray a b) (ray c d) := by
  unfold relation ray
  rw [oppositeX ac,oppositeX ad,oppositeX bc,oppositeX bd,oppositeY ac,oppositeY bc]
  rcases separate_axis u v e with ⟨g,h,w⟩|⟨g,h,w⟩
  · rw [← g,← h,← w]
    ring_nf
    simp [show (2:Bit)=0 from by decide,show (4:Bit)=0 from by decide,show (8:Bit)=0 from by decide]
  rw [← g,← h]
  ring_nf
  simp [show (2:Bit)=0 from by decide,show (4:Bit)=0 from by decide]

end
end Channel.Planar
