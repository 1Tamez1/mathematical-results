import Channel.TheoremEight

/-! The closed probability simplex with r+1 coordinates in the ambient
maximum norm. The decoder will always produce probability vectors. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r : ℕ}

def total (x : Vec r) := ∑ i, x i

lemma total_cont (r : ℕ) : Continuous (total (r:=r)) := by unfold total; fun_prop

lemma total_dist (x y : Vec r) : |total x - total y| ≤ (r:ℝ) * dist x y := by
  rw [total,total,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have t (i : Fin r) (_ : i ∈ Finset.univ) : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  simpa using Finset.sum_le_sum t

def probabilities (r : ℕ) : Set (Vec (r+1)) :=
  {x | Cube x ∧ total x = 1}

lemma probabilities_compact (r : ℕ) : IsCompact (probabilities r) := by
  have e : probabilities r =
      Set.Icc (0:Vec (r+1)) 1 ∩ {x | total x = 1} := by
    ext x
    exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2⟩,
      fun h => ⟨fun i => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq (total_cont _) continuous_const)

def task (r : ℕ) : Problem (r+1) 0 (r+1) where
  domain := probabilities r
  compact := probabilities_compact r
  side := 0
  value := id

def tail (x : Vec (r+1)) : Vec r := fun j => x j.succ
def complete (y : Vec r) : Vec (r+1) := Fin.cons (1-total y) y

lemma tail_le (x y : Vec (r+1)) : dist (tail x) (tail y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  exact fun i => dist_le_pi_dist x y i.succ

lemma total_cons (a : ℝ) (z : Vec r) :
    total (Fin.cons a z : Vec (r+1)) = a + total z := by
  simp [total,Fin.sum_univ_succ]

lemma completed {x : Vec (r+1)} (hx : x ∈ probabilities r) :
    x 0 + total (tail x) = 1 := by
  simpa only [total,tail,Fin.sum_univ_succ] using hx.2

lemma tail_cube {x : Vec (r+1)} (hx : x ∈ probabilities r) : Cube (tail x) :=
  fun i => hx.1 i.succ

lemma tail_total {x : Vec (r+1)} (hx : x ∈ probabilities r) : total (tail x) ≤ 1 :=
  by linarith [completed hx,(hx.1 0).1]

lemma complete_in {y : Vec r} (v : Cube y) (q : total y ≤ 1) :
    complete y ∈ probabilities r := by
  have t : 0 ≤ total y := Finset.sum_nonneg fun i _ => (v i).1
  constructor
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [complete,q,t]
    simpa [complete] using v i
  rw [complete,total_cons,sub_add_cancel]

lemma complete_le (x y : Vec r) :
    dist (complete x) (complete y) ≤ (r+1:ℝ) * dist x y := by
  rw [dist_pi_le_iff (by positivity)]
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [complete,Fin.cons_zero,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm (total y)]
    exact (total_dist x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  simp only [complete,Fin.cons_succ]
  exact (dist_le_pi_dist x y i).trans (le_mul_of_one_le_left dist_nonneg (by simp))

lemma complete_cont (r : ℕ) : Continuous (complete (r:=r)) :=
  (LipschitzWith.of_dist_le_mul (K:=⟨r+1,by positivity⟩) (complete_le (r:=r))).continuous

end
end Channel.Simplex
