import Constants.KernelStep
import Constants.ArcPrice

/-! Integer implementation of the transition. Characterizing the ceiling
by an equivalence avoids any implicit real-number computation. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {i : Rule} {p d l m h v k : ℕ}

def scoreBase := 1000000000000

def rup (x y : ℕ) := (x+y-1)/y

def transition (i : Rule) (p d l m h : ℕ) :=
  let zt := atom i.T p d
  let t := zt.2 ^ d
  let u := zt.1 ^ d
  let z := i.Z
  let a := hits i.Z p
  rup (((t-u)^2*l + 2*u*(t-u)*m + u^2*m)*z + u^2*a*(h-m)) (t^2*z)




lemma rup_ok {x y : ℕ} (a : 0 < y) : rup x y ≤ k ↔ x ≤ k*y := by
  rw [rup,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul a,Nat.succ_mul]
  omega

lemma raw_transition {t u z a : ℕ} (pt : 0 < t) (pz : 0 < z)
    (ut : u ≤ t) (mh : m ≤ h) :
    rup (((t-u)^2*l + 2*u*(t-u)*m + u^2*m)*z + u^2*a*(h-m)) (t^2*z) ≤ k ↔
      mix ((u:ℝ)/t) ((u:ℝ)/t) ((a:ℝ)/z) l m h ≤ k := by
  rw [rup_ok (by positivity),←Nat.cast_le (α:=ℝ)]
  push_cast [Nat.cast_sub ut,Nat.cast_sub mh]
  unfold mix
  have t0 : 0 < (t:ℝ) := by positivity
  have z0 : 0 < (z:ℝ) := by positivity
  field_simp
  constructor <;> intro hh <;> linarith only [hh]

lemma hits_cap {T p : ℕ} (h : 0 < T) : hits T p ≤ T := by
  unfold hits
  have := Nat.div_le_self (T-1) p;omega

lemma risk_cap {T p : ℕ} (h : 0 < T) : risk T p ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast hits_cap (p:=p) h) (by positivity)

lemma transition_ok (a : Legal i) (mh : m ≤ h) :
    transition i p d l m h ≤ k ↔
      mix (value i.T p d ^ d) (value i.T p d ^ d) (risk i.Z p) l m h ≤ k := by
  have pt := a.Tpos
  have pz := a.Zpos
  unfold transition risk value quot
  rw [div_pow,←Nat.cast_pow,←Nat.cast_pow]
  have q := atom_pos (p:=p) (d:=d) pt
  exact raw_transition (by positivity) pz (Nat.pow_le_pow_left (value_raw pt) _) mh

lemma transition_upper (a : Legal i) (mh : m ≤ h) :
    mix (value i.T p d ^ d) (value i.T p d ^ d) (risk i.Z p) l m h ≤ transition i p d l m h :=
  (transition_ok a mh).mp le_rfl

lemma transition_inc (a : Legal i) (lm : l ≤ m) (mh : m ≤ h) (hv : h ≤ v)
    (pd : 0 < d) :
    transition i p d l m h ≤ transition i p (d+1) m h v := by
  rw [transition_ok a mh]
  have nn := value_nn i.T p d
  have cap := value_le (p:=p) (d:=d) a.Tpos
  apply (mix_inc (v:=(v:ℝ)) nn cap (risk_nonneg _ _) (risk_cap a.Zpos)
    (by exact_mod_cast lm) (by exact_mod_cast mh) (by exact_mod_cast hv) _ pd).trans
  have v := pow_le_pow_left₀ nn (value_next a.Tpos) (d+1)
  exact (mix_bound (pow_nonneg nn _) (pow_nonneg nn _) (risk_nonneg _ _) v v
    (pow_le_one₀ (value_nn _ _ _) (value_le a.Tpos)) (by exact_mod_cast mh)
    (by exact_mod_cast hv)).trans (transition_upper a hv)

lemma transition_le (a : Legal i) (lm : l ≤ m) (mh : m ≤ h) :
    transition i p d l m h ≤ h := by
  rw [transition_ok a mh]
  exact mix_ceiling (risk_cap a.Zpos) (by exact_mod_cast lm) (by exact_mod_cast mh)
    (pow_nonneg (value_nn _ _ _) _) (pow_le_one₀ (value_nn _ _ _) (value_le a.Tpos))

end
end BD.Optim.Flex
