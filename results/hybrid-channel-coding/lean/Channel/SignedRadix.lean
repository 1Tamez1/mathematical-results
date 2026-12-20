import Channel.Torus
import Channel.FoldSignal

/-! Small signed lifts of all observed phase differences force equality
of the positive and negative digit vectors by successive divisibility. -/
namespace Channel.Roll
open Fold Presentation.Mesh Finset
noncomputable section

variable {r n q Q h : ℕ} {t : ℝ} {x y : Vec r}

def asVec (v : Fin r → ℕ) : Vec r := fun i => v i

lemma split (n : ℕ) (u : 0 < q) (v : Fin r → ℕ) :
    ∃ B : ℤ, (radix n v:ℝ) = (q:ℝ)*B + (q:ℝ)*mix n q (asVec v) := by
  refine ⟨↑(∑ i, ((n+1)^i.val / q)*v i : ℕ),?_⟩
  rw [Int.cast_natCast,radix_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,mix,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have g : (q:ℝ)*coeff n q i.val = (((n+1)^i.val % q:ℕ):ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  have f : (((n+1)^i.val % q:ℕ):ℝ) + (q:ℝ)*(((n+1)^i.val / q:ℕ):ℝ) =
      (((n+1)^i.val:ℕ):ℝ) := by exact_mod_cast Nat.mod_add_div ((n+1)^i.val) q
  rw [Nat.cast_mul,Nat.cast_mul,asVec,← mul_assoc,← mul_assoc,g,← f]
  ring

lemma near (n : ℕ) (u : 0 < q) (a : 0 ≤ t) (v w : Fin r → ℕ)
    (b : ∀ i, |x i-y i-((v i:ℝ)-w i)| ≤ t)
    (g : Arc t (mix n q x) (mix n q y)) :
    ∃ B : ℤ, |(((radix n v:ℤ)-radix n w-(q:ℤ)*B:ℤ):ℝ)| ≤ q*((r+1:ℝ)*t) := by
  obtain ⟨z,hz⟩ := g
  have p := mix_diff (x:=x-asVec v) (y:=y-asVec w) n u a
    (fun i => by rw [Pi.sub_apply,Pi.sub_apply,asVec,asVec,sub_sub_sub_comm]; exact b i)
  have f (x y : Vec r) : mix n q (x-y) = mix n q x - mix n q y := by
    simp only [mix,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [f,f] at p
  have e : |mix n q (asVec v)-mix n q (asVec w)-(z:ℝ)| ≤ (r+1:ℝ)*t := by
    obtain ⟨d,l⟩ := abs_le.mp p
    obtain ⟨j,k⟩ := abs_le.mp hz
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨A,hA⟩ := split n u v
  obtain ⟨B,hB⟩ := split n u w
  refine ⟨A-B+z,?_⟩
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hA,hB]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) q))
  conv_rhs => lhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  rw [← abs_mul]
  exact le_of_eq (congrArg abs (by ring))

lemma match_digits (u : 0 < Q) (f : (n+1)^r ≤ Q^h) (a : 0 ≤ t)
    (s : (Q:ℝ)*((r+1:ℝ)*t) < 1)
    {v w : Fin r → ℕ} (dv : ∀ i, v i ≤ n) (dw : ∀ i, w i ≤ n)
    (b : ∀ i, |x i-y i-((v i:ℝ)-w i)| ≤ t)
    (g : ∀ j : Fin h, Arc t (mix n (Q^(j.val+1)) x) (mix n (Q^(j.val+1)) y)) :
    v = w := by
  have divs (i : ℕ) (hi : i ≤ h) : (Q:ℤ)^i ∣ ((radix n v:ℤ)-radix n w) := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact raise_divisor i u s (ih (by omega))
        (near n (pow_pos u _) a v w b (g ⟨i,hi⟩))
  have p : (radix n v:ℤ) < (Q:ℤ)^h := by exact_mod_cast (radix_bound dv).trans_le f
  have p' : (radix n w:ℤ) < (Q:ℤ)^h := by exact_mod_cast (radix_bound dw).trans_le f
  have small : |(radix n v:ℤ) - radix n w| < (Q:ℤ)^h := by
    rw [abs_lt]
    omega
  have eq := Int.eq_zero_of_abs_lt_dvd (divs h le_rfl) small
  exact radix_inj dv dw (by exact_mod_cast sub_eq_zero.mp eq)

lemma strip (u : 0 < Q) (f : (n+1)^r ≤ Q^h) (a : 0 ≤ t)
    (s : (Q:ℝ)*((r+1:ℝ)*t) < 1)
    (d : ∀ i, |x i-y i| ≤ n) (b : ∀ i, Arc t (x i) (y i))
    (g : ∀ j : Fin h, Arc t (mix n (Q^(j.val+1)) x) (mix n (Q^(j.val+1)) y)) :
    ∀ i, |x i-y i| ≤ t := by
  have p : t < 1 := by
    have l : t ≤ ((r:ℝ)+1)*t := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) a]
    exact (l.trans (le_mul_of_one_le_left (a.trans l)
      (show (1:ℝ) ≤ Q by exact_mod_cast u))).trans_lt s
  unfold Arc at b
  choose z hz using b
  have bounds (i) : (z i).toNat ≤ n ∧ (-z i).toNat ≤ n := by
    obtain ⟨e,j⟩ := abs_le.mp (hz i)
    obtain ⟨l,m⟩ := abs_le.mp (d i)
    have h : |z i| < (n:ℤ)+1 := by
      apply (Int.cast_lt (R:=ℝ)).mp
      rw [Int.cast_abs,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_lt]
      constructor <;> linarith
    rw [abs_lt] at h
    omega
  have c (i) : (((z i).toNat:ℝ)-(-z i).toNat) = (z i:ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg (z i)
  have eq := match_digits (x:=x) (y:=y) u f a s
    (fun i => (bounds i).1) (fun i => (bounds i).2) (fun i => by rw [c]; exact hz i) g
  intro i
  have h := c i
  rw [show (z i).toNat = (-z i).toNat from congrFun eq i,sub_self] at h
  simpa only [← h,sub_zero] using hz i

end
end Channel.Roll
