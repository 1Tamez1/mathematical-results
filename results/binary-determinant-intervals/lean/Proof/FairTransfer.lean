import Proof.FairSquare
import Proof.FlipTransfer
import Proof.Completion

/-! A complete Fourier route to Theorem A, via the explicit
bounds for the final square, the coordinate completion, and the primitive-frame theorem. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
noncomputable section

variable {n d N : ℕ}

lemma bits_budget {a : ℕ} (h : cutoff ≤ n) (lim : a ≤ 14000000000) : (n:ℤ)^a ≤ (2:ℤ)^(30*Flip.budget n) := by
  rw [←Int.cast_le (R:=ℝ),Int.cast_pow,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  apply le_trans _ (exp_le_two _)
  rw [←log_le_iff_le_exp (pow_pos (Flip.real_pos h) _),log_pow]
  have e : (a:ℝ) ≤ 14000000000 := by exact_mod_cast lim
  have b := Flip.budget_ge n
  unfold Flip.clock at b
  have u := mul_le_mul_of_nonneg_right e (show 0 ≤ log (n:ℝ) by linarith [Flip.log4 h])
  push_cast
  linarith [Flip.log4 h]

lemma pay {a : ℕ} (h : cutoff ≤ n) (lim : a ≤ 14000000000) (size : N+250 ≤ 2*n) :
    (n:ℤ)^a + ((N+250:ℕ):ℤ)*(N:ℤ)^5 ≤ 2^(40*Flip.budget n) := by
  have v := Flip.valid h
  have p := Flip.size h
  have t := v.tall
  have sq : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  have nn : N ≤ 2^(Flip.budget n+1) := by rw [pow_succ]; have := v.sq_nat; omega
  have b : N^5 ≤ 2^(16*Flip.budget n) := by
    apply (Nat.pow_le_pow_left nn 5).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ (v.bank_room size)
  exact add_le_add (bits_budget h lim)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast b) (Int.natCast_nonneg _))

lemma width_paid (h : cutoff ≤ n) : width n ≤ 6*Flip.budget n := by
  have b := Flip.budget_ge n
  unfold Flip.clock at b
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  linarith [width_log h,Flip.log4 h]

theorem transfer_of_square {a : ℕ} (h : threshold ≤ n) (lim : a ≤ 14000000000)
    (square : ∃ G : Square (n+width n), Binary G ∧ G.det ≠ 0 ∧
      (∀ p : Nat.Primes, n+width n ≤ (G.map (Int.castRingHom (ZMod p.val))).rank + 240) ∧
      M n ≤ n^a * G.det.natAbs) (hd : d ≤ M n) :
    Realized (n+50000*Flip.budget n) d := by
  have hn := threshold_ge.trans h
  have big := Flip.size hn
  have t := (Flip.valid hn).tall
  have fit := (Flip.valid hn).large
  have widthcost := width_paid hn
  let N := n+width n
  have size : N+250 ≤ 2*n := by unfold N; omega
  obtain ⟨G,g,nz,df,high⟩ := square
  obtain ⟨Y,fy,dy,A,s,c,bs,_,corner,sz,prim,_,ret⟩ :=
    lemma_seven g nz df (by omega)
  let E := botSet (Fin N) Y
  have ce : E.card = 250 := bot_size.trans c
  have re : (E.erase s).card = 249 := by rw [card_erase_of_mem bs,ce]
  have order : Fintype.card (Fin N ⊕ Y) = N+250 := by rw [Fintype.card_sum,Fintype.card_fin,c]
  have bits (i j : Fin N ⊕ Y) (ne : i ≠ s) (hi : i ∉ E.erase s) (hj : j ∉ E) :
      Bit (A i j) := by
    have notin : i ∉ E := fun h => hi (mem_erase.mpr ⟨ne,h⟩)
    rcases i with i|i
    · rcases j with j|j
      · rw [corner]; exact g i j
      exact (hj (bot_right _)).elim
    exact (notin (bot_right _)).elim
  have z : cof A s s ≠ 0 := abs_pos.mp ((abs_pos.mpr nz).trans_le ret)
  have pos : 1 ≤ (n:ℤ)^a := one_le_pow₀ (by omega)
  have reach : (d:ℤ) ≤ (n:ℤ)^a * |cof A s s| := by
    have l := (Int.ofNat_le.mpr (hd.trans high))
    rw [Nat.cast_mul,Nat.cast_pow,Int.natCast_natAbs] at l
    exact l.trans (mul_le_mul_of_nonneg_left ret (by linarith))
  have p := scaled_primitive_interval (s:=s) (j:=s) (A:=A) (k:=40*Flip.budget n)
    (B:=(N:ℤ)^5) (C:=E) (R:=E.erase s) pos (primitive_iff_completion.mp prim)
    (fun i _ j => sz i j) (pow_nonneg (Int.natCast_nonneg N) _) bits (by rw [order]; exact pay hn lim size) z reach
  rw [re,ce,order] at p
  apply p.pad
  unfold N
  omega

theorem transfer (h : threshold ≤ n) (hd : d ≤ M n) :
    Realized (n+50000*Flip.budget n) d :=
  transfer_of_square (a:=exponent) h (by decide) (twelve h) hd

def constant : ℝ := 12*(threshold:ℝ)

theorem all_orders_of
    (step : ∀ {n d : ℕ}, threshold ≤ n → d ≤ M n → Realized (n+50000*Flip.budget n) d)
    (h : 2 ≤ n) (hd : d ≤ M n) : Realized (n+added constant n) d := by
  have up : (10:ℝ)^15 ≤ threshold := by exact_mod_cast threshold_ge
  have lg := log_lower h
  rcases le_total threshold n with hi|lo
  · apply (step hi hd).pad
    apply Nat.add_le_add_left
    rw [←Nat.cast_le (α:=ℝ),added]
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    have v := Flip.budget_upper (threshold_ge.trans hi)
    unfold constant
    nlinarith only [v,mul_le_mul_of_nonneg_right up (show 0 ≤ log (n:ℝ) by linarith),
      show 0 ≤ log (n:ℝ) by linarith]
  have base := step (n:=threshold) le_rfl (hd.trans (M_mono lo))
  have floor : 6*threshold ≤ added constant n := by
    rw [←Nat.cast_le (α:=ℝ),added]
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    unfold constant
    nlinarith only [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) threshold)]
  apply base.pad
  have := (Flip.valid threshold_ge).large
  omega

theorem all_orders (h : 2 ≤ n) (hd : d ≤ M n) : Realized (n+added constant n) d :=
  all_orders_of (fun {_ _} => transfer) h hd

theorem interval_theorem :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ D : ℤ, 0 ≤ D → D ≤ (M n:ℤ) →
      ∃ (U : Square (n+⌈c * log (n:ℝ)⌉₊)) (s j : Fin (n+⌈c * log (n:ℝ)⌉₊)),
        Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D ∧ Binary (U.updateRow s (pick j)) ∧
        (U.updateRow s (pick j)).det = D := by
  have p : 0 < threshold := (show 0 < cutoff by decide).trans_le threshold_ge
  refine ⟨constant,by unfold constant; positivity,?_⟩
  intro n hn D lo hi
  have e : (D.toNat:ℤ) = D := Int.toNat_of_nonneg lo
  exact e ▸ realized_iff.mp (all_orders hn (d:=D.toNat) (by omega))

end
end BD.Fair
