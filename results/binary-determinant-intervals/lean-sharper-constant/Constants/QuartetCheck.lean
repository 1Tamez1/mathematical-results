import Constants.Accumulation

/-! Each row certificate carries two previous indices and two fresh
positions outside the common submask. The accumulated list is internal
to the kernel evaluation. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped symmDiff
variable {n H : ℕ} {S : Fin n → Finset ℕ} {P Q U W T : Finset ℕ}
variable {F A B R Y Z : Finset ℕ} {i j : Fin n}
variable {f : ℕ → ℕ} {a b d c e k m q : ℕ} {v : List ℕ}

def shared (p a b y : ℕ) := p &&& a &&& b &&& y

lemma mask_and (a b : ℕ) : points (a &&& b) = points a ∩ points b := by
  ext i;simp [Nat.testBit_and]

lemma mask_xor (a b : ℕ) : points (a ^^^ b) = points a ∆ points b := by
  ext i
  simp only [mem_symmDiff,mem_points,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma pair_bits {s t : ℕ} (h : s ≠ t) : (points (2^s ||| 2^t)).card = 2 := by
  have e : points (2^s ||| 2^t) = insert s {t} := by
    ext i;simp only [mem_insert,mem_singleton,mem_points,Nat.testBit_or,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    tauto
  rw [e,card_insert_of_notMem (by simpa using h),card_singleton]

def valid4 (p a b y u w : ℕ) :=
  y = p ^^^ a ^^^ b ∧ u ≠ w ∧ difference y (shared p a b y) = 2^u ||| 2^w

instance (p a b y u w : ℕ) : Decidable (valid4 p a b y u w) := by
  unfold valid4;infer_instance

lemma valid4.sound {p y u w : ℕ} (h : valid4 p a b y u w) :
    Quartet (points p) (points a) (points b) (points y) (points (shared p a b y)) := by
  refine ⟨by rw [h.1,mask_xor,mask_xor],?_,?_,?_,?_,?_⟩
  · simp only [shared,mask_and];exact inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  · simp only [shared,mask_and];exact inter_subset_left.trans (inter_subset_left.trans inter_subset_right)
  · simp only [shared,mask_and];exact inter_subset_left.trans inter_subset_right
  · simp only [shared,mask_and];exact inter_subset_right
  rw [←minus,h.2.2,pair_bits h.2.1]

def supportA (d i : ℕ) := (d >>> (32*i))%4096
def supportB (d i : ℕ) := (d >>> (32*i+12))%4096
def firstPos (d i : ℕ) := (d >>> (32*i+24))%16
def otherPos (d i : ℕ) := (d >>> (32*i+28))%16

def accumulate (c d : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0,i,_,v => past v i i
  | m+1,i,r,v =>
    let q := nextRate (label c i) (label c (i+1)) r
    let a := supportA d i
    let b := supportB d i
    if q=1 then accumulate c d m (i+1) (2*q) (1::v)
    else if a ≤ i ∧ b ≤ i ∧ valid4 (label c i) (label c a) (label c b)
        (label c (i+1)) (firstPos d i) (otherPos d i) then
      accumulate c d m (i+1) (2*q) (advancePrice v i a b q::v)
    else 0

def capacity (c d n : ℕ) := accumulate c d n 0 1 [0]

lemma checked {i r : ℕ} (h : Prefix (label c) n H n) (l : i+m=n)
    (u : r=2^(points (label c i)).card) (s : Built (label c) n H i v)
    (ok : 0 < accumulate c d m i r v) :
    ∃ x, Built (label c) n H n x ∧ past x n n = accumulate c d m i r v := by
  induction m generalizing i r v with
  | zero =>
    rw [Nat.add_zero] at l;subst i
    exact ⟨v,s,rfl⟩
  | succ m ih =>
    have li : i<n := by omega
    obtain ⟨t,z⟩ := check_power (h.near _ li) u
    have q : (nextRate (label c i) (label c (i+1)) r:ℤ)=rate (points (label c (i+1))) := by
      rw [t,rate];push_cast;rfl
    rw [accumulate] at ok ⊢
    split
    next g =>
      rw [if_pos g] at ok
      exact ih (by omega) z (s.first h li (by rw [←q,g];rfl)) ok
    next g =>
      rw [if_neg g] at ok
      split
      next v =>
        rw [if_pos v] at ok
        exact ih (by omega) z (s.more h li v.1 v.2.1 q v.2.2.sound) ok
      next v => rw [if_neg v] at ok;omega



theorem quartet_entry {D : ℕ} (p : 0<n) (bank : Codec H k) (s : 0 < check n H c)
    (ok : 0 < capacity c d n) (pay : D ≤ H*(1+capacity c d n)) :
    Realized (n+k+2) D := by
  obtain ⟨f,_⟩ := check_sound s
  have st : Built (label c) n H 0 [0] := by
    refine ⟨0,fun j a => ?_,fun i h => by omega⟩
    rw [show j=0 by omega,dotProduct_zero]
    decide
  obtain ⟨x,g,w⟩ := checked f (by omega : 0+n=n)
    (by rw [label,points_zero,card_empty,pow_zero] : 1=2^(points (label c 0)).card) st ok
  apply g.deliver f p bank
  rw [w];exact pay

theorem quartet_cover (pn : 0<n) (bank : Codec H k) (s : 0 < check n H c)
    (ok : 0 < capacity c d n)
    (pay : (b+1)^(b+1) ≤ (H*(1+capacity c d n))^2 * 2^(2*b)) :
    BD.Optim.Covers b (n+k+2) := by
  intro t ht
  apply quartet_entry pn bank s ok
  apply ht.trans
  have cmp := (normalized_squared b).trans pay
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right cmp (by positivity))


end
end BD.Optim.Cube
