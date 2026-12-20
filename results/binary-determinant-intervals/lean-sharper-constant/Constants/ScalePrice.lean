import Constants.DuplexFrame
import Constants.HadamardNet
import Constants.Stitch
import Constants.SoloRate

/-! The scale is only ceil(√n). Use the independent finite interval
result at a small input and the lower bound for M at that input. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
open Fast
variable {x : ℝ}

def rate (x : ℝ) := log x - 1.45 - log (log x - 1.45)
def depth (x : ℝ) := ⌈(x+0.2)/rate x⌉₊
def size (x : ℝ) := depth x + added 8.9 (depth x)

lemma rate_le (h : 8192 ≤ x) :
    0.6 * log x ≤ rate x ∧ rate x ≤ log x - 1.45 := by
  have t := (light_log h).1
  have w : 0 < log x-1.45 := by linarith
  have u := log_le_sub_one_of_pos (by positivity : 0 < (log x-1.45)/2^3)
  rw [log_div w.ne' (by norm_num),log_pow] at u
  push_cast at u
  unfold rate
  constructor <;> linarith only [t,u,log_nonneg (by linarith : 1 ≤ log x-1.45),log_two_lt_d9]

lemma depth_bounds (h : 8192 ≤ x) :
    512 ≤ depth x ∧ (depth x:ℝ) ≤ x ∧ (depth x:ℝ) ≤ (x+0.2)/rate x+1 := by
  have ⟨low,high⟩ := rate_le h
  have v : 5 ≤ rate x := by linarith [(light_log h).1]
  have p : 0 < rate x := by linarith
  have s : 512 ≤ (x+0.2)/rate x := by
    rw [le_div_iff₀ p];linarith [(light_log h).2]
  have t := Nat.ceil_lt_add_one (show 0 ≤ (x+0.2)/rate x by linarith)
  have f : (x+0.2)/rate x ≤ x-1 := by rw [div_le_iff₀ p];nlinarith
  unfold depth
  exact ⟨by exact_mod_cast s.trans (Nat.le_ceil _),by linarith,t.le⟩

lemma depth_paid (h : 8192 ≤ x) :
    x+0.2 ≤ (depth x:ℝ)*(log (depth x:ℝ)-1.45) := by
  have xp : 0 < x := by linarith
  have l := (light_log h).1
  have lp : 0 < log x-1.45 := by linarith
  have r := rate_le h
  have u : x+0.2 ≤ (depth x:ℝ)*rate x :=
    (div_le_iff₀ (show 0 < rate x by linarith [r.1])).mp (Nat.le_ceil _)
  have g : x/(log x-1.45) ≤ (depth x:ℝ) := by
    rw [div_le_iff₀ lp]
    linarith only [u,mul_le_mul_of_nonneg_left r.2 (Nat.cast_nonneg (α:=ℝ) (depth x))]
  have t := log_le_log (by positivity) g
  rw [log_div xp.ne' lp.ne'] at t
  apply u.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold rate;linarith only [t]

lemma size_bounds (h : 8192 ≤ x) :
    (size x:ℝ) ≤ 2*x ∧ (size x:ℝ) ≤ (x+0.2)/rate x + 8.9*log x + 2 := by
  have ⟨p,q,z⟩ := depth_bounds h
  have v : 1 ≤ (depth x:ℝ) := by exact_mod_cast (show 1 ≤ depth x by omega)
  have l := log_le_log (by linarith : 0 < (depth x:ℝ)) q
  have c := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 8.9) (log_nonneg v))
  unfold size added;rw [Nat.cast_add]
  constructor <;> linarith only [q,z,l,c,h,(light_log h).2]

lemma order_large (h : 8192 ≤ log (n:ℝ)) : 2^26 ≤ n := by
  have hn := big_order h
  have t : log ((2:ℝ)^26) ≤ log n := by rw [log_pow];push_cast;linarith [log_two_lt_d9]
  exact_mod_cast (log_le_log_iff (by positivity) (Fast.npos hn)).mp t

theorem scalar (h : 8192 ≤ log (n:ℝ)) : Entry (size (log (n:ℝ))) (radius n) := by
  let x := log (n:ℝ)
  let t := depth x
  have d : 512 ≤ t := (depth_bounds h).1
  have hn : 10^6 ≤ n := by have := order_large h;omega
  have p := Fast.npos (by omega : 65536 ≤ n)
  have r : 0 < (radius n:ℝ) := by exact_mod_cast radius_pos hn
  have l := log_le_log r (radius_le hn)
  rw [log_mul (by norm_num) (by positivity),log_sqrt p.le] at l
  have bound : log (radius n:ℝ) ≤ log (M t:ℝ) := by
    have e : x+0.2 ≤ 2*log (M t:ℝ) :=
      (depth_paid h).trans (log_lower_M (show 256 ≤ t by omega))
    unfold x at e
    linarith only [e,l,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.1)]
  apply (below_nine (by omega : 2 ≤ t)).entry (by positivity)
  exact_mod_cast (log_le_log_iff r (M_pos t)).mp bound

end
end BD.Optim.Duplex
