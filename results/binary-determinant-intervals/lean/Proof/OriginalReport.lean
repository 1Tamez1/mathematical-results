import Proof.OriginalDraw

/-! A final test using only integer arithmetic. The designated unit row
is deleted when computing the gcd. No modular histories are tested. -/
namespace BD.Original
open Finset Matrix Real Presentation.DetRange
open scoped Classical
noncomputable section

def weight (n : ℕ) := n^Distance.exponent
def bill (n k : ℕ) := weight n + (n+k+250)*(n+k)^5
def digits (n k : ℕ) := Nat.clog 2 (bill n k)
def order (n k : ℕ) := n+k+251+501*(2+2*digits n k)

def Accept {n : ℕ} (A : Square n) (k : ℕ) (R : Trial.Report) :=
  R.n = n+k+250 ∧ R.Ready (heightBits (n+k)) 248 ∧
  |A.det| ≤ (weight n:ℤ)*|R.A.det|

variable {n k : ℕ} {A : Square n} {R : Trial.Report}

def finish (G : Fair.Pad (Fin n) k) : Draw Trial.Report :=
  Trial.frame (2^heightBits (n+k)) 248 G

theorem finish_bound (p : Plan n k) (mx : A.det = (M n:ℤ))
    {G : Fair.Pad (Fin n) k} (t : Third n k G) :
    Trial.rate^498 ≤ (finish G).prob (Accept A k) := by
  obtain ⟨b,nz,d,gain⟩ := t
  have large := Flip.size p.initial
  obtain ⟨ht,sz,_⟩ := height_fixed (N:=n+k) (a:=250) (by omega) (by omega)
  have deficit : deficiency G (248+1) := fun l => (d l).trans (by decide)
  have eq : Fintype.card (Fair.Both (Fin n) k) = n+k := by simp [Fair.Both]
  rw [←eq] at sz ht
  have q := Trial.frame_bound (d:=248) b nz deficit ht rfl sz
  rw [eq] at q
  apply q.trans
  apply Draw.mono
  rintro R ⟨len,ready,dt⟩
  rw [eq] at len
  refine ⟨len,ready,?_⟩
  rw [mx,abs_of_nonneg (Int.natCast_nonneg _),weight,Nat.cast_pow]
  exact gain.trans (mul_le_mul_of_nonneg_left dt (by positivity))

lemma Plan.room (p : Plan n k) : n+k+250 ≤ 2*n := by
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  linarith [p.paid,Flip.log4 p.initial,log_at_scale p.initial]

lemma Plan.budget (p : Plan n k) : digits n k ≤ 40*Flip.budget n := by
  rw [digits,Nat.clog_le_iff_le_pow (by decide)]
  have q := Fair.pay (a:=Distance.exponent) p.initial (by decide) p.room
  unfold bill weight
  exact_mod_cast q

lemma Plan.order_bound (p : Plan n k) :
    order n k ≤ n + ⌈100000000000000*log (n:ℝ)⌉₊ := by
  have paid : k ≤ 6*Flip.budget n := by
    have low := Flip.budget_ge n
    unfold Flip.clock at low
    rw [←Nat.cast_le (α:=ℝ)]
    push_cast
    linarith [p.paid,Flip.log4 p.initial]
  have budget := p.budget
  have e : 50000*Flip.budget n ≤ ⌈100000000000000*log (n:ℝ)⌉₊ := by
    rw [←Nat.cast_le (α:=ℝ)]
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    linarith [Flip.budget_upper p.initial]
  have := (Flip.valid p.initial).tall
  unfold order
  omega

theorem sound (p : Plan n k) (ok : Accept A k R) {D : ℕ} (u : (D:ℤ) ≤ |A.det|) :
    Realized (order n k) D := by
  obtain ⟨len,⟨ce,mem,unit,bd,prim,nC⟩,dt⟩ := ok
  have re : (R.E.erase R.s).card = 249 := by rw [card_erase_of_mem mem,ce]
  have count : Fintype.card R.X = n+k+250 := len
  have large := Flip.size p.initial
  obtain ⟨_,_,hi⟩ := height_fixed (N:=n+k) (a:=250) (by omega) (by omega)
  have pay : (weight n:ℤ) + (Fintype.card R.X:ℤ)*(2:ℤ)^heightBits (n+k) ≤ 2^digits n k := by
    rw [count]
    have low : weight n + (n+k+250)*2^heightBits (n+k) ≤ bill n k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
    have good : bill n k ≤ 2^digits n k :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_refl _)
    exact_mod_cast low.trans good
  have pw : (1:ℤ) ≤ weight n := by
    exact_mod_cast (show 1 ≤ weight n from Nat.one_le_pow _ _ (by omega))
  have pr := primitive_iff_completion.mp (primitive_iff_gcd.mpr prim)
  have det : (R.A.updateRow R.s (pick R.s)).det = R.A.det := by
    rw [←unit,updateRow_eq_self]
  have bits (i j : R.X) (ne : i ≠ R.s) (hi : i ∉ R.E.erase R.s) (hj : j ∉ R.E) :
      Bit (R.A i j) :=
    bd.bits i j (fun x => hi (mem_erase.mpr ⟨ne,x⟩)) hj
  have t := scaled_primitive_interval (s:=R.s) (j:=R.s) (A:=R.A) (D:=D)
    (R:=R.E.erase R.s) (C:=R.E) pw pr (fun i _ j => bd.bound i j) (by positivity)
    bits pay (det.trans_ne nC) (by rw [det]; exact u.trans dt)
  rw [re,ce,count] at t
  apply t.pad
  unfold order
  omega

end
end BD.Original
