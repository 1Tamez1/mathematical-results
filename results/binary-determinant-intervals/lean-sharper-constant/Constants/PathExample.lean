import Constants.Contract
import Constants.Certify

/-! A short explicit test path. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

lemma path_pref {C : ℕ} (size : 2 ≤ C) (k : ℕ) {l : List Rule} (ok : Path C l) :
    Path C (List.replicate k bits ++ l) := by
  intro i hi
  rcases List.mem_append.mp hi with a|a
  · have eq := (List.mem_replicate.mp a).2
    subst i;exact ⟨Or.inl rfl,size,by change 1 ≤ C;omega⟩
  exact ok i a

lemma path_cons {T Z L G C H : ℕ} (h : 0 < T ∧ 0 < Z ∧ 0 < L ∧ T/2 ≤ H ∧
    2^G+Z ≤ 2*H*H+1 ∧ T ≤ C ∧ Z ≤ C) (c : Codec H L) {l : List Rule} (r : Path C l) :
    Path C (Rule.mk T Z L G :: l) := by
  rintro i hi
  obtain ⟨p,q,z,hx,hy,u,v⟩ := h
  rcases List.mem_cons.mp hi with rfl|a
  · have ph : 0 < H := by
      by_contra! no
      have := show 0 < 2^G by positivity
      rw [show H=0 by omega,mul_zero] at hy
      omega
    exact ⟨Or.inr ⟨p,q,z,_,centered_room c ph hx,hy⟩,u,v⟩
  exact r _ a

lemma path_skew {T Z L G C H : ℕ} (h : 0 < T ∧ 0 < Z ∧ 0 < L ∧ 0 < H ∧ T ≤ 2*H+2 ∧
    2^G+Z ≤ 2*H*(H+1)+1 ∧ T ≤ C ∧ Z ≤ C) (c : Skew H L) {l : List Rule} (r : Path C l) :
    Path C (Rule.mk T Z L G :: l) := by
  rintro i hi
  obtain ⟨p,q,z,ph,hx,hy,u,v⟩ := h
  rcases List.mem_cons.mp hi with rfl|a
  · exact ⟨Or.inr ⟨p,q,z,_,skew_room c ph hx,hy⟩,u,v⟩
  exact r _ a

set_option maxHeartbeats 2000000 in
theorem route8589 : Route 8589 13 1 48 0 15 := by
  let l := List.replicate 15 bits ++ [Rule.mk 3 1 1 0,⟨8,4,5,0⟩,⟨44,22,9,0⟩]
  have ok : Path 44 l := by
    refine path_pref (by decide) 15 ?_
    exact path_cons (H:=1) (by decide) codec_one
      (path_cons (H:=4) (by decide) codec_four
        (path_cons (H:=22) (by decide) (odd_codec (d:=4) (by decide) (by decide))
          (by simp [Path])))
  exact route (N:=8589) (d:=13) (R:=1) ok (by decide) (by unfold l;decide +kernel)

end
end BD.Optim.Flex
