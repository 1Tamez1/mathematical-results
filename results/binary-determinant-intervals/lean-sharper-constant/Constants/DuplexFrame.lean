import Constants.DuplexBuild

/-! The two-scale construction costs a single scalar of size ceil(√n),
and sixty fixed positions. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}

def frame (n k : ℕ) := Drive.principal n + 60 + k
def order (n k : ℕ) := frame n k + 2 + 2*least (Fast.pairHeight (frame n k))

theorem framed (hn : 2^26 ≤ n) (scale : Entry k (radius n)) :
    Frame (M n) (frame n k) := by
  obtain ⟨X,f,d,A,s,sz,det⟩ := Drive.lifted (by omega) (Drive.credit0 (by omega : 420000 ≤ n))
  norm_num at det
  have avail : 20*(Drive.principal n+15) ≤ 21*n := by
    have e := Drive.principal_estimate (by omega : 65536 ≤ n)
    have h : 65536 ≤ n := by omega
    have a : 20*((Drive.principal n:ℝ)+15) ≤ 21*n := by
      linarith only [e,Fast.root_bound (Fast.base_log h),Fast.x5800 h,Fast.base_log h]
    exact_mod_cast a
  obtain ⟨Y,fy,dy,B,h,small,rise,cheap⟩ := prepare hn (by omega) s
  apply (assemble (by omega) h (by omega) cheap scale (det.trans rise)).pad
  unfold frame;omega

theorem effective (hn : 2^26 ≤ n) (scale : Entry k (radius n)) :
    Covers n (order n k) :=
  (framed hn scale).shared (Fast.pair_charge (by unfold frame;omega)) (least_ok _)

end
end BD.Optim.Duplex
