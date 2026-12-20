import Proof.OriginalReport

/-! Complete independent trials with the distance law. Reject singular
perturbations before sampling the fair border. -/
namespace BD.Original
open Finset Matrix Real Filter Presentation.DetRange
open scoped Classical
noncomputable section

variable {n k : ℕ} {A : Square n}

def outcome (A : Square n) (k : ℕ) : Option Trial.Report → Prop
  | none => False
  | some R => Accept A k R

def continueFrom (k : ℕ) (B : Square n) : Draw (Option Trial.Report) :=
  if B.det = 0 then Draw.pure none else
    ((columns B k).bind fun H => (rows H).bind finish).map some

def trial [NeZero n] (h : cutoff ≤ n) (k : ℕ) (A : Square n) : Draw (Option Trial.Report) :=
  (perturb h A).bind (continueFrom k)

lemma progress [NeZero n] (p : Plan n k) (mx : A.det = (M n:ℤ)) {B : Square n} (s : First B) :
    1/2 * (1/2 * Trial.rate^498) ≤ (continueFrom k B).prob (outcome A k) := by
  rw [continueFrom,if_neg s.2.2.1,Draw.map_prob]
  have pos := Trial.rate_pos
  apply Draw.bind_ge (columns_bound p s) (by positivity)
  intro H h
  apply Draw.bind_ge (rows_bound p s h) (by positivity)
  exact fun _ t => finish_bound p mx t

def attempts (n : ℕ) : ℝ := 16^499 * (n:ℝ)^(3*Flip.C)

lemma positive (h : cutoff ≤ n) : 0 < attempts n := by
  have := Flip.real_pos h
  unfold attempts
  positivity

lemma simplify (h : cutoff ≤ n) :
    1/attempts n = exp (-3*Flip.clock n)/4 * (1/2 * (1/2 * Trial.rate^498)) := by
  have a : (n:ℝ)^(3*Flip.C) = exp (3*Flip.clock n) := by
    rw [←exp_log (by have := Flip.real_pos h; positivity : 0 < (n:ℝ)^(3*Flip.C)),log_pow]
    unfold Flip.clock Flip.C
    push_cast
    congr 1
    ring
  rw [attempts,a,neg_mul,exp_neg,Trial.rate,div_pow,one_pow,pow_succ (16:ℝ) 498]
  rw [one_div,mul_inv,one_div]
  generalize (16:ℝ)^498 = a
  ring

variable [NeZero n]

theorem probability (p : Plan n k) (b : Binary A) (mx : A.det = (M n:ℤ)) :
    1/attempts n ≤ (trial p.initial k A).prob (outcome A k) := by
  rw [trial,simplify p.initial]
  have pos := Trial.rate_pos
  exact Draw.bind_ge (perturb_bound p.initial b mx) (by positivity) fun _ => progress p mx

theorem sampled (p : Plan n k) (b : Binary A) (mx : A.det = (M n:ℤ)) :
    let μ := trial p.initial k A
    let pass := outcome A k
    order n k ≤ n + ⌈100000000000000*log (n:ℝ)⌉₊ ∧
    (∀ R, pass R → ∀ D : ℤ, 0 ≤ D → D ≤ (M n:ℤ) → Entry (order n k) D) ∧
    1/attempts n ≤ μ.prob pass ∧
    (∀ m, μ.misses pass m = (1-μ.prob pass)^m) ∧
    Tendsto (μ.misses pass) atTop (nhds 0) ∧
    (∑' m, μ.misses pass m) ≤ attempts n := by
  have s := probability p b mx
  have a := positive p.initial
  refine ⟨p.order_bound,?_,s,Draw.misses_eq _ _,Draw.no_stall _ _ ((one_div_pos.mpr a).trans_le s),
    Draw.expected_bound _ _ a s⟩
  rintro (_|R) ok D l u
  · exact False.elim ok
  have z : ((D.toNat:ℕ):ℤ) ≤ |A.det| := by
    rw [Int.toNat_of_nonneg l,mx,abs_of_nonneg (Int.natCast_nonneg _)]
    exact u
  have w := realized_iff.mp (sound p ok z)
  rwa [Int.toNat_of_nonneg l] at w

end
end BD.Original
