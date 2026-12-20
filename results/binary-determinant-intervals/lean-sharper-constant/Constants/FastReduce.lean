import Constants.FastSelect
import Constants.Game
import Constants.Certify
import Constants.ExplicitBanks

/-! Three is the new stopping point for ordinary binary lines.
The last two pairs exploit the quadratic corner range to amplify
the determinant by at least 16384 in total. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {m a d n s : ℕ} {A : Matrix X X ℤ}

structure Sound (A : Matrix X X ℤ) (n d : ℕ) : Prop where
  low : n ≤ Fintype.card X
  binary : Binary A
  nz : A.det ≠ 0
  dist : Strong A (protectedWidth n)
  defic : deficiency A d

theorem bit_step (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n)
    (h : Sound A n (d+1)) (le : 3 ≤ d) :
    ∃ B : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ, Sound B n d ∧ |A.det| ≤ 2*|B.det| := by
  obtain ⟨u,v,choice⟩ := select_border hn h.low hi h.binary h.nz h.dist (by decide)
    (by decide) (band4 hn)
  obtain ⟨z,bit,t⟩ := choose_corner A (signal u) (signal v)
  obtain ⟨strong,df⟩ := choice z
  refine ⟨_,⟨h.low.trans (by simp),?_,?_,strong,?_⟩,t⟩
  · rintro (i|i) (j|j)
    · exact h.binary i j
    · exact signal_bit v i
    · exact signal_bit u j
    exact bit
  · intro e;rw [e,abs_zero,mul_zero] at t;exact h.nz (abs_nonpos_iff.mp t)
  intro p
  have up := h.defic p
  rcases df p with l|l <;> omega

theorem high {t : ℕ} (hn : 65536 ≤ n) (hi : 20*(Fintype.card X+t) ≤ 21*n)
    (h : Sound A n (3+t)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 3 ∧ Fintype.card Y ≤ Fintype.card X + t ∧ |A.det| ≤ 2^t*|B.det| := by
  induction t generalizing X with
  | zero => exact ⟨X,inferInstance,inferInstance,A,h,by omega,by simp⟩
  | succ t ih =>
    obtain ⟨B,b,q⟩ := bit_step (d:=3+t) hn (by omega) h (by omega)
    obtain ⟨Z,fi',de',C,hC,cC,qC⟩ := ih (by rw [Fintype.card_sum,Fintype.card_unit];omega) b
    rw [Fintype.card_sum,Fintype.card_unit] at cC
    refine ⟨Z,fi',de',C,hC,by omega,q.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left qC (by norm_num)

theorem boost {e L H G : ℕ} (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n)
    (h : Sound A n (e+2)) (ha : 0 < a) (ht : a ≤ 512)
    (band : Band n a e) (codec : Codec H L) (size : (a+1)/2 ≤ H)
    (ph : 0 < H) (pay : 2^G ≤ 2*H*H) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n (e+1) ∧ Fintype.card Y ≤ Fintype.card X + 1 + 2*L ∧ 2^G*|A.det| ≤ |B.det| := by
  obtain ⟨u,v,choice⟩ := select_border hn h.low hi h.binary h.nz h.dist ha ht band
  obtain ⟨f,_,q⟩ := Flex.free_sign A.det (adjoin A (signal u) (signal v) 0).det G 1
  let z := f 0
  obtain ⟨strong,df⟩ := choice z
  have height : |z| ≤ 2*(H:ℤ)*H := by
    have := (q 0).1
    have t : (2:ℤ)^G ≤ 2*(H:ℤ)*H := by exact_mod_cast pay
    unfold z;omega
  have small (w : Seeds X a) (i : X) : |signal w i| ≤ (H:ℤ) :=
    (digit_limits (w i)).trans (by exact_mod_cast size)
  obtain ⟨Y,fi,de,B,g,lo,sz,b,tr⟩ :=
    Flex.issue_pair h.binary codec ph (small u) (small v) height
  have det : 2^G*|A.det| ≤ |B.det| := by rw [tr.det,Flex.big_corner];exact (q 0).2
  rw [Fintype.card_sum,Fintype.card_unit] at lo sz
  refine ⟨Y,fi,de,B,⟨h.low.trans (by omega),b,?_,tr.strong strong,?_⟩,sz,det⟩
  · have := abs_pos.mpr h.nz
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) det)
  intro p
  apply (tr.defect p).trans
  have up := h.defic p
  rcases df p with l|l <;> omega

lemma deficit_bounds (hn : 65536 ≤ n) : 18 ≤ deficit n ∧ 20*(deficit n+17) ≤ n := by
  have cx := (dial_estimates hn).2.2.1
  unfold deficit;omega

theorem reduce (hn : 65536 ≤ n) (h : Sound A n (deficit n)) (hx : Fintype.card X = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 1 ∧ Fintype.card Y ≤ n + deficit n + 17 ∧
        |A.det| ≤ 2^(deficit n-17)*|B.det| := by
  have ⟨gd,hd⟩ := deficit_bounds hn
  let t := deficit n - 3
  have gt : 3+t = deficit n := by unfold t;omega
  have h' : Sound A n (3+t) := gt.symm ▸ h
  obtain ⟨X3,fi3,de3,B3,h3,c3,q3⟩ := high hn (by omega) h'
  obtain ⟨X2,fi2,de2,B2,h2,c2,q2⟩ := boost hn (e:=1) (by omega) h3 (by decide)
    (by decide) (band3 hn) codec_one (by decide) (by decide) (G:=1) (by decide)
  have code : Codec 64 8 := stage8
  obtain ⟨X1,fi1,de1,B1,h1,c1,q1⟩ := boost hn (e:=0) (by omega) h2 (by decide)
    (by decide) (band2 hn) code (by decide) (by decide) (G:=13) (by decide)
  refine ⟨X1,fi1,de1,B1,h1,by omega,q3.trans ?_⟩
  rw [show t=deficit n-17+14 by omega,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [q2,q1]

end
end BD.Optim.Fast
