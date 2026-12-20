import Constants.Sweep

/-! No external evaluation rule. The order and all arithmetic are
checked by kernel reduction on one natural-number certificate. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

def sweep (n H c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,v => v
  | m+1,i,e,r,v =>
    let x := label c i
    let y := label c (i+1)
    let q := nextRate x y r
    if y ≤ n ∧ e &&& 2^y = 0 ∧ difference y x = freshBit c i ∧
        (difference x y = 0 ∨ difference x y = lostBit c i) ∧ q ≤ 2*H then
      sweep n H c m (i+1) (e ||| 2^y) (2*q) (q+(q-1)*v)
    else 0

def check (n H c : ℕ) := sweep n H c n 0 1 1 0

variable {n H c i m e r v k D b : ℕ}

lemma sweep_sound (l : i+m=n) (h : Prefix (label c) n H i)
    (s : Seen c i e) (u : r=2^(points (label c i)).card) (w : (v:ℤ)=score (label c) i)
    (ok : 0 < sweep n H c m i e r v) :
    Prefix (label c) n H n ∧ (sweep n H c m i e r v:ℤ) = score (label c) n := by
  induction m generalizing i e r v with
  | zero =>
    rw [Nat.add_zero] at l
    subst i
    exact ⟨h,w⟩
  | succ m ih =>
    rw [sweep] at ok ⊢
    split
    next t =>
      rw [if_pos t] at ok
      obtain ⟨sm,z,ins,del,bd⟩ := t
      have adj := check_adj ins del
      obtain ⟨f,g⟩ := check_power adj u
      have q : (nextRate (label c i) (label c (i+1)) r : ℤ) =
          rate (points (label c (i+1))) := by rw [f,rate];push_cast;rfl
      have cost : rate (points (label c (i+1))) ≤ 2*(H:ℤ) := by
        rw [←q];exact_mod_cast bd
      apply ih (by omega) (new_prefix h s sm z adj cost) (unseen_step s) g _ ok
      have po : 1 ≤ nextRate (label c i) (label c (i+1)) r := by
        rw [f];exact one_le_pow₀ (by decide)
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub po,Nat.cast_one,w,q,score]
    next t =>
      rw [if_neg t] at ok;omega

lemma check_sound (ok : 0 < check n H c) :
    Prefix (label c) n H n ∧ (check n H c:ℤ) = score (label c) n := by
  have st : Prefix (label c) n H 0 :=
    ⟨rfl,fun i e => by rw [show i=0 by omega,label];omega,
      fun i j t a => by omega,fun i e => by omega,fun i e => by omega⟩
  have seen : Seen c 0 1 := by
    intro j h
    rw [show j=0 by omega,label,mem_points];decide
  exact sweep_sound (by omega : 0+n=n) st seen
    (by rw [label,points_zero,card_empty,pow_zero]) (by simp [score]) ok

theorem cube_entry (pn : 0<n) (bank : Codec H k) (ok : 0 < check n H c)
    (pay : D ≤ H*(1+check n H c)) :
    Realized (n+k+2) D := by
  obtain ⟨f,e⟩ := check_sound ok
  apply subset_interval pn f bank
  rw [←e];exact_mod_cast pay

theorem cube_cover (pn : 0<n) (bank : Codec H k) (ok : 0 < check n H c)
    (pay : (b+1)^(b+1) ≤ (H*(1+check n H c))^2 * 2^(2*b)) :
    BD.Optim.Covers b (n+k+2) := by
  intro t ht
  apply cube_entry pn bank ok
  apply ht.trans
  have cmp := (normalized_squared b).trans pay
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right cmp (by positivity))


end
end BD.Optim.Cube
