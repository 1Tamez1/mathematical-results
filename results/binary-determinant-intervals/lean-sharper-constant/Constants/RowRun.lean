import Constants.RowProgram

/-! Reuse the grouped slope and packed rate certificates on a general
terminal potential. -/
namespace BD.Optim.Coupled
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex Amplify
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w N C a k d t j : ℕ} {u v : ℕ → ℝ} {F G : Table}
    {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
    {Z R S U V : ℝ}
open Flex.DP
variable {b : ℕ} {l : List Rule} {orders : List ℕ}
variable {vs : List ℕ}

lemma Program.lower {x y : ℝ} (p : Program N C w u Z V S x F)
    (hy : 0 ≤ y) (le : y ≤ x) : Program N C w u Z V S y F := by
  obtain ⟨G,f,q,produce⟩ := p.run
  refine ⟨p.good,hy,p.vp,G,f,q,?_⟩
  intro n _ s A ba nz nn sz room
  obtain ⟨B,hB,d,df,volb⟩ := produce s A ba nz nn sz room
  exact ⟨B,hB,d,df,(mul_le_mul_of_nonneg_right le (positive nz room).le).trans volb⟩

lemma through (p : Program N C w (DP.tally vs) Z V S b F)
    (h : 2*a < DP.base) (ok : level (DP.shift a w k vs) = true) :
    Program N C (w+(k+1)) (DP.tally (DP.shift a w k vs)) Z V S (DP.scaled a k b) F := by
  let s := ramps a k (DP.initial a (w+1)) vs
  have move : DP.tally (DP.shift a w k vs) = linear vs s (k+1) :=
    tally_moved (ramps_size _ _ _ _) _
  have finish := accepted ok
  rw [move] at finish
  have aux (i : ℕ) (hi : i ≤ k+1) :
      Program N C (w+i) (linear vs s i) Z V S (b*(1-2*(portion a h).a)^i) F := by
    induction i with
    | zero => rw [linear_zero,pow_zero,mul_one,Nat.add_zero];exact p
    | succ i ih =>
      have now := ih (by omega)
      have good := linear_good p.good finish hi
      have rate := price_step h (show i ≤ k by omega) now.good
      exact now.extend good rate (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (portion_pos h).le _)) (by rw [pow_succ,mul_assoc])
  apply Program.lower _ (Nat.cast_nonneg _) (kept h (k+1) b)
  rw [move];exact aux _ le_rfl

lemma run_ok (code : ℕ) (p : Program N C w (DP.tally vs) Z V S b F)
    {M y r : ℕ} (e : DP.execute code j w vs b = (M,y,r)) (pos : 0 < r) :
    ∃ z, Program N C M (DP.tally z) Z V S r F ∧ z.headD cash = y := by
  induction j generalizing w vs b with
  | zero =>
    simp only [DP.execute,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨vs,p,rfl⟩
  | succ j ih =>
    rw [DP.execute] at e
    split at e
    next ok => exact ih (through p ok.1 ok.2) e
    next =>
      simp only [Prod.mk.injEq] at e
      omega


theorem Program.start [NeZero n] (p : Program N C w v Z V S R F)
    (nn : n ≤ N) (size : n ≤ w) (room : V*v 0 < scoreBase) :
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ potential N C B F < scoreBase-Z ∧
      R*((M n:ℝ)*(scoreBase-V*v 0)) ≤ S*(vol B*(scoreBase-Z-potential N C B F)) := by
  obtain ⟨A,b,h⟩ := maximizer n
  have nz : A.det ≠ 0 := by
    intro e; have u := one_le_M n;rw [e,Int.natAbs_zero] at h;omega
  obtain ⟨G,f,pay,produce⟩ := p.run
  have em : debt N C A ∅ G + Z ≤ V*v 0 := by rw [debt_zero];exact pay _
  obtain ⟨B,hb,d,df,volb⟩ := produce ∅ A b nz nn (by simpa) (by linarith)
  rw [vol_cast,h] at volb
  exact ⟨B,hb,d,df,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith only [em] : (scoreBase:ℝ)-V*v 0 ≤ scoreBase-Z-debt N C A ∅ G)
    (M_pos n).le) p.nn).trans volb⟩


end
end BD.Optim.Coupled
