import Constants.BinLayers

/-! Counting a linear congruence in a rectangle, with no restriction
on whether the scale is invertible modulo p. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}

def rect (p H t k i j : ℕ) :=
  (shell k i ×ˢ shell k j).filter (fun z => z.1+H*z.2 ≡ t [MOD p])

def code (p H i j : ℕ) (z : ℕ × ℕ) :=
  ((z.1-i+H*(z.2-j))/p,(z.1-i)/H)

lemma index {x : ℕ} (e : x ∈ shell k i) :
    i ≤ x ∧ x-i < (shell k i).card := by
  unfold shell at *;rw [Nat.card_Icc];rw [mem_Icc] at e;omega

lemma rect_inj {t : ℕ} (_hp : 0 < p) (hH : 0 < H) :
    Set.InjOn (code p H i j) (↑(rect p H t k i j) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab e
  simp only [mem_coe,rect,mem_filter,mem_product] at hxy hab
  simp only [code,Prod.mk.injEq] at e
  have x0 := (index hxy.1.1).1
  have y0 := (index hxy.1.2).1
  have a0 := (index hab.1.1).1
  have b0 := (index hab.1.2).1
  let X := x-i+H*(y-j)
  let A := a-i+H*(b-j)
  have old := hxy.2.trans hab.2.symm
  have key : X ≡ A [MOD p] := by
    have u : x+H*y = i+H*j+X := by unfold X;rw [Nat.mul_sub];have := Nat.mul_le_mul_left H y0;omega
    have v : a+H*b = i+H*j+A := by unfold A;rw [Nat.mul_sub];have := Nat.mul_le_mul_left H b0;omega
    rw [u,v] at old
    exact Nat.ModEq.add_left_cancel' _ old
  have eq : X = A := by
    calc
      _ = X%p+p*(X/p) := (Nat.mod_add_div _ _).symm
      _ = A%p+p*(A/p) := by rw [show X%p=A%p from key,show X/p=A/p from e.1]
      _ = _ := Nat.mod_add_div _ _
  have md := congrArg (fun z => z%H) eq
  simp only [X,A,Nat.add_mul_mod_self_left] at md
  have d : x-i = a-i := by
    calc
      _ = (x-i)%H+H*((x-i)/H) := (Nat.mod_add_div _ _).symm
      _ = (a-i)%H+H*((a-i)/H) := by rw [md,e.2]
      _ = _ := Nat.mod_add_div _ _
  unfold X A at eq
  rw [d] at eq
  have := Nat.eq_of_mul_eq_mul_left hH (Nat.add_left_cancel eq)
  congr 1 <;> omega

lemma rect_card {t : ℕ} (hp : 0 < p) (hH : 0 < H) :
    (rect p H t k i j).card ≤
      (((shell k i).card+H*(shell k j).card)/p+1)*((shell k i).card/H+1) := by
  let M := (shell k i).card
  let N := (shell k j).card
  let R := range ((M+H*N)/p+1) ×ˢ range (M/H+1)
  have c : R.card = ((M+H*N)/p+1)*(M/H+1) := by simp [R]
  rw [←show R.card = _ from c]
  apply card_le_card_of_injOn _ _ (rect_inj hp hH)
  rintro ⟨x,y⟩ h
  obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp h).1
  have e := (index u).2.le
  have f := (index v).2.le
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr (Nat.div_le_div_right
    (Nat.add_le_add e (Nat.mul_le_mul_left _ f)))),
    mem_range.mpr (Nat.lt_succ.mpr (Nat.div_le_div_right e))⟩


lemma floor_cast {m n : ℕ} (p : 0 < n) :
    (↑(m/n:ℕ):ℝ) ≤ (m:ℝ)/n := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self m n

def major (p H : ℕ) (x y : ℝ) :=
  (x^2/(H:ℝ) + x + x*y + (H:ℝ)*y)/(p:ℝ) + x/(H:ℝ) + 1

lemma rect_major {t : ℕ} (hp : 0 < p) (hH : 0 < H) (k i j : ℕ) :
    ∑ x ∈ shell k i, ∑ y ∈ shell k j, flag (x+H*y ≡ t [MOD p]) ≤
      major p H (length k i) (length k j) := by
  have eq : ∑ x ∈ shell k i, ∑ y ∈ shell k j, flag (x+H*y ≡ t [MOD p]) =
      ((rect p H t k i j).card:ℝ) := by
    unfold rect
    rw [←sum_boole, sum_product]
    apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases h : x+H*y ≡ t [MOD p] <;> simp [flag,h]
  rw [eq]
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (rect_card hp hH))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  apply le_trans (mul_le_mul (add_le_add (floor_cast hp) le_rfl)
    (add_le_add (floor_cast hH) le_rfl) (by positivity) (by positivity))
  unfold major length
  push_cast
  exact le_of_eq (by field_simp;ring)

def joint (p H t k : ℕ) :=
  ∑ x ∈ range (2*k+1), ((2*k).choose x:ℝ) *
    ∑ y ∈ range (2*k+1), ((2*k).choose y:ℝ) * flag (x+H*y ≡ t [MOD p])

lemma mix_bound {t : ℕ} (hp : 0 < p) (hH : 0 < H) (k : ℕ) :
    joint p H t k ≤
      ∑ i ∈ range (k+1), layer k i *
        ∑ j ∈ range (k+1), layer k j * major p H (length k i) (length k j) := by
  unfold joint
  rw [←mix]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (layer_nn (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp_rw [←mix]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (rect_major hp hH k i j)
    (layer_nn (Nat.le_of_lt_succ (mem_range.mp hj)))



def peak (k : ℕ) := (Nat.centralBinom k:ℝ)
def second (k : ℕ) := ∑ i ∈ range (k+1), layer k i * length k i ^ 2

lemma one_axis (p H k : ℕ) (x : ℝ) :
    ∑ j ∈ range (k+1), layer k j * major p H x (length k j) =
    ((x^2/(H:ℝ)+x)*peak k + (x+H)*4^k)/(p:ℝ) + (x/(H:ℝ)+1)*peak k := by
  let c := (x^2/(H:ℝ)+x)/(p:ℝ)+x/(H:ℝ)+1
  let d := (x+H)/(p:ℝ)
  have e (j) : layer k j * major p H x (length k j) =
      c*layer k j + d*(layer k j*length k j) := by unfold c d major;ring
  simp_rw [e]
  rw [sum_add_distrib,←mul_sum,←mul_sum,layer_sum,width_sum]
  unfold peak c d;ring

lemma two_axes (p H k : ℕ) :
    ∑ i ∈ range (k+1), layer k i *
      ∑ j ∈ range (k+1), layer k j * major p H (length k i) (length k j) =
    ((second k/H+4^k)*peak k + ((4:ℝ)^k+H*peak k)*4^k)/p +
      ((4:ℝ)^k/H+peak k)*peak k := by
  let c := H*4^k/(p:ℝ)+peak k
  let d := (peak k+4^k)/p + peak k/H
  let e := peak k/H/p
  have a (i) : layer k i *
      (((length k i^2/(H:ℝ)+length k i)*peak k + (length k i+H)*4^k)/(p:ℝ) +
        (length k i/(H:ℝ)+1)*peak k) =
        c*layer k i + d*(layer k i*length k i) + e*(layer k i * length k i ^ 2) := by
    unfold c d e;ring
  simp_rw [one_axis,a]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,layer_sum,width_sum]
  unfold c d e second peak;ring


end
end BD.Optim.Duplex
