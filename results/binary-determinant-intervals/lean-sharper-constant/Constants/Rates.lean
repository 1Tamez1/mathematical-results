import Constants.Portfolio

/-! Integer upper bounds for pivot probabilities, including the cost
of the drift factor. One exact power per block is enough. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace DP
variable {a q w j k d t : ℕ} {v u : List ℕ}
def base : ℕ := 65536
def cash : ℕ := 2^52
def saving : ℕ := 2^512


def cup (x y : ℕ) := (x+y-1)/y

def initial (a w : ℕ) := cup (cash*(base-a)^(w+1)) ((base-2*a)*base^w)

def higher (a q : ℕ) := cup (q*(base-a)) base

theorem cup_le (x : ℕ) {y : ℕ} (p : 0 < y) : x ≤ y*cup x y := by
  unfold cup
  have := Nat.mod_add_div (x+y-1) y
  have := Nat.mod_lt (x+y-1) p
  omega

theorem cup_bound (x : ℕ) {y : ℕ} (p : 0 < y) :
    (x:ℝ) ≤ y*(cup x y:ℝ) := by exact_mod_cast cup_le x p

lemma bp : 0 < base := by decide
lemma cp : 0 < cash := by decide
lemma sp : 0 < saving := pow_pos (by decide : 0 < 2) 512

lemma base_pos : 0 < (base:ℝ) := by exact_mod_cast bp
lemma cash_pos : 0 < (cash:ℝ) := by exact_mod_cast cp

def portion (a : ℕ) (h : 2*a < base) : Rate :=
  ⟨a/(base:ℝ),div_nonneg (by positivity) base_pos.le,by
    rw [←mul_div_assoc,div_le_iff₀ base_pos,one_mul];exact_mod_cast h.le⟩

lemma portion_left (h : 2*a < base) :
    1-(portion a h).a = (↑(base-a:ℕ):ℝ)/base := by
  rw [Nat.cast_sub (by omega : a ≤ base)]
  change 1-(a:ℝ)/base=_
  have := base_pos
  field_simp

lemma portion_keep (h : 2*a < base) :
    1-2*(portion a h).a = (↑(base-2*a:ℕ):ℝ)/base := by
  rw [Nat.cast_sub h.le]
  push_cast
  change 1-2*((a:ℝ)/base)=_
  have := base_pos
  field_simp

lemma portion_pos (h : 2*a < base) : 0 < 1-2*(portion a h).a := by
  rw [portion_keep]
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt h) base_pos

def Pays (r : Rate) (w q : ℕ) := (cash:ℝ)*(1-r.a)^w ≤ (1-2*r.a)*q

lemma initial_pays (h : 2*a < base) (w : ℕ) : Pays (portion a h) (w+1) (initial a w) := by
  have p := Nat.sub_pos_of_lt h
  have bp' := bp
  have e := cup_bound (cash*(base-a)^(w+1)) (y:=(base-2*a)*base^w) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow] at e
  rw [Pays,portion_keep,portion_left,div_pow,pow_succ (base:ℝ)]
  have := base_pos
  unfold initial
  field_simp
  linarith only [e]

lemma higher_pays (h : 2*a < base) (p : Pays (portion a h) w q) :
    Pays (portion a h) (w+1) (higher a q) := by
  have e := cup_bound (q*(base-a)) bp
  rw [Nat.cast_mul] at e
  have t : (q:ℝ)*(1-(portion a h).a) ≤ (higher a q:ℝ) := by
    rw [portion_left,←mul_div_assoc,div_le_iff₀ base_pos,mul_comm _ (base:ℝ)]
    exact e
  unfold Pays
  rw [pow_succ,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right p (by linarith [(portion a h).half] :
    0 ≤ 1 - (portion a h).a)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left t (portion_pos h).le

lemma kept (h : 2*a < base) (k b : ℕ) :
    (↑((base-2*a)^k*b/base^k:ℕ):ℝ) ≤ b*(1-2*(portion a h).a)^k := by
  rw [portion_keep,div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos base_pos _),
    mul_comm (b:ℝ)]
  exact_mod_cast Nat.div_mul_le_self ((base-2*a)^k*b) (base^k)

end DP
end
end BD.Optim.Flex
