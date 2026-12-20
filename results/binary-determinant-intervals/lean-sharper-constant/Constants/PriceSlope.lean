import Constants.PriceList

/-! The minimum integer slope satisfying both endpoint tests.
The right neighbour is computed first. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace DP
variable {a q w j k d t : ℕ} {v u : List ℕ}

def bump (q k x y r : ℕ) :=
  max (cup (q*(y-x)) cash) (cup (q*(y-x+k*r)) (cash+k*q))

def ramps (a k : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | q, x::v =>
    let s := ramps a k (higher a q) v
    bump q k x (v.headD cash) (s.headD 0)::s

lemma ramps_size (a k q : ℕ) (v : List ℕ) : v.length = (ramps a k q v).length := by
  induction v generalizing q with
  | nil => rfl
  | cons x v ih => simp only [ramps,List.length_cons,←ih]

lemma bump_ok (q k x y r : ℕ) (hj : j ≤ k) :
    (q:ℝ)*((y+(j:ℝ)*r)-(x+(j:ℝ)*bump q k x y r)) ≤ cash*(bump q k x y r:ℝ) := by
  let z : ℝ := bump q k x y r
  let l := y-x
  have cmp : (y:ℝ)-x ≤ l := by
    rw [sub_le_iff_le_add];exact_mod_cast (show y ≤ l+x by unfold l;omega)
  have f : q*(l:ℝ) ≤ cash*z := by
    have e := cup_bound (q*l) cp
    rw [Nat.cast_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) cash_pos.le)
  have g : q*((l:ℝ)+k*r) ≤ (cash+(k:ℝ)*q)*z := by
    have p := cp
    have e := cup_bound (q*(l+k*r)) (y:=cash+k*q) (by omega)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) (by positivity))
  have b : q*(l:ℝ)+k*(q*(r:ℝ)) ≤ cash*z+k*(q*z) := by linarith only [g]
  have h := affine_le (Nat.cast_nonneg j) (Nat.cast_le.mpr hj) f b
  change _ ≤ cash*z
  change (q:ℝ)*((y+(j:ℝ)*r)-(x+(j:ℝ)*z)) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) q)]

def slot (v s : List ℕ) (j d : ℕ) : ℝ := term cash v d + (j:ℝ)*(term 0 s d:ℝ)

lemma slot_cons (x y : ℕ) (v s : List ℕ) (j d : ℕ) :
    slot (x::v) (y::s) j (d+1) = slot v s j d := by
  simp only [slot,term_step]

lemma term_one (e x : ℕ) (v : List ℕ) : term e (x::v) 1 = v.headD e := rfl

lemma no_raw (a q j k : ℕ) :
    (q:ℝ)*(slot [] (ramps a k q []) j 1 - slot [] (ramps a k q []) j 0) ≤
      cash*(term 0 (ramps a k q []) 0:ℝ) := by
  simp only [ramps,slot,term_empty,sub_self,mul_zero,Nat.cast_zero,le_refl]

lemma slot_first (q x b : ℕ) (v s : List ℕ)
    (test : (q:ℝ)*(((v.headD cash:ℕ)+(j:ℝ)*(s.headD 0))-(x+(j:ℝ)*b)) ≤ cash*(b:ℝ)) :
    (q:ℝ)*(slot (x::v) (b::s) j 1 - slot (x::v) (b::s) j 0) ≤
      cash*(term 0 (b::s) 0:ℝ) := by
  simp only [slot,term_one,term_zero,List.headD_cons]
  exact test

lemma raw_zero (a q : ℕ) (hj : j ≤ k) (v : List ℕ) :
    (q:ℝ)*(slot v (ramps a k q v) j 1 - slot v (ramps a k q v) j 0) ≤
      cash*(term 0 (ramps a k q v) 0:ℝ) := by
  cases v with
  | nil => exact no_raw _ _ _ _
  | cons x v =>
    rw [ramps]
    exact slot_first q x _ v _ (bump_ok q k x _ _ hj)

lemma raw_step (h : 2*a < base) (hq : Pays (portion a h) w q)
    (hj : j ≤ k) (v : List ℕ) (d : ℕ) :
    ∃ b, Pays (portion a h) (w+d) b ∧
      (b:ℝ)*(slot v (ramps a k q v) j (d+1) - slot v (ramps a k q v) j d) ≤
        cash*(term 0 (ramps a k q v) d:ℝ) := by
  induction d generalizing v q w with
  | zero => exact ⟨q,hq,raw_zero _ _ hj _⟩
  | succ d ih =>
    rw [show w+d.succ = w+1+d by omega]
    cases v with
    | nil =>
      obtain ⟨b,hb,_⟩ := ih (higher_pays h hq) []
      exact ⟨b,hb,by simp [slot,ramps]⟩
    | cons x v =>
      obtain ⟨b,hb,e⟩ := ih (higher_pays h hq) v
      refine ⟨b,hb,?_⟩
      simp only [ramps,slot_cons,term_step]
      exact e

lemma price_local (h : 2*a < base) (hq : Pays (portion a h) w q)
    (hj : j ≤ k) (v : List ℕ) (d : ℕ) :
    ∃ b, Pays (portion a h) (w+d) b ∧
      (b:ℝ)*(linear v (ramps a k q v) j (d+2) - linear v (ramps a k q v) j (d+1)) ≤
        cash*slope (ramps a k q v) (d+1) := by
  simpa only [linear,tally,slope,slot,show d+2-1=d+1 by omega,Nat.add_sub_cancel]
    using raw_step h hq hj v d

lemma price_real {r : Rate} {x z : ℝ} (h : 0 < 1-2*r.a)
    (hq : Pays r w q) (hz : 0 ≤ x) (le : q*x ≤ cash*z) (j : ℕ) :
    x*(1-r.a)^(w+j) ≤ (1-2*r.a)*z := by
  have p := sub_nonneg.mpr (show r.a ≤ 1 by linarith [r.half])
  have t := pow_le_pow_of_le_one p (sub_le_self 1 r.pos) (show w ≤ w+j by omega)
  apply (mul_le_mul_of_nonneg_left t hz).trans
  apply le_of_mul_le_mul_left _ cash_pos
  unfold Pays at hq
  linarith only [mul_le_mul_of_nonneg_right hq hz,mul_le_mul_of_nonneg_left le h.le]

lemma price_step (h : 2*a < base) (hj : j ≤ k)
    (hv : ScalePrice (linear v (ramps a k (initial a (w+1)) v) j)) :
    Transition (w+j+1) (linear v (ramps a k (initial a (w+1)) v) (j+1))
      (linear v (ramps a k (initial a (w+1)) v) j) (portion a h) := by
  refine ⟨portion_pos h,linear_more _ _ j,?_⟩
  rintro (_|d) hd
  · omega
  obtain ⟨b,hb,e⟩ := price_local h (initial_pays h (w+1)) hj v d
  let s := ramps a k (initial a (w+1)) v
  have eq : linear v s (j+1) (d+1)-linear v s j (d+1) = slope s (d+1) := by
    simp only [linear,Nat.cast_add,Nat.cast_one];ring
  rw [eq,show w+j+1+(d+1) = w+1+1+d+j by omega]
  exact price_real (portion_pos h) hb (sub_nonneg.mpr (hv.mono (Nat.le_succ _))) e j

end DP
end
end BD.Optim.Flex
