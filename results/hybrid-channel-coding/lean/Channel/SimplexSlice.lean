import Channel.SimplexChart

/-! A fixed affine hard cube inside the simplex and the ordinary query
comparison. No noise conversion is needed in either direction. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r k : ℕ} {L ε δ p : ℝ}

def shrink (r : ℕ) : ℝ := ((r:ℝ)+1)⁻¹
def embed (x : Vec r) := complete (shrink r • x)
def extract (z : Vec (r+1)) := ((r:ℝ)+1) • tail z

lemma shrink_pos (r : ℕ) : 0 < shrink r := by unfold shrink; positivity

lemma embed_in (x : Vec r) (v : Cube x) : embed x ∈ probabilities r := by
  have t := shrink_pos r
  apply complete_in
  · intro j
    rw [Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg t.le (v j).1,(mul_le_of_le_one_right t.le (v j).2).trans
      (inv_le_one_of_one_le₀ (by simp))⟩
  have h : total x ≤ r := by
    simpa [total] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (v i).2)
  simp only [total,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,shrink]
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  exact h.trans (le_add_of_nonneg_right zero_le_one)

lemma embed_le (x y : Vec r) : dist (embed x) (embed y) ≤ dist x y := by
  refine (complete_le _ _).trans_eq ?_
  rw [scaled_dist (shrink_pos _).le,shrink,mul_inv_cancel_left₀ (by positivity)]

lemma extract_embed (x : Vec r) : extract (embed x) = x := by
  have v : tail (complete (shrink r • x)) = shrink r • x := by ext; simp [tail,complete]
  rw [extract,embed,v,shrink,smul_inv_smul₀ (by positivity)]

def slice (r : ℕ) : Slice (task r) r (r+1) where
  point := embed
  fixed := 0
  read := extract
  point_meas := ((complete_cont _).comp
    (continuous_const.smul continuous_id)).measurable
  read_meas := (show Continuous (extract (r:=r)) by unfold extract tail; fun_prop).measurable
  inside := embed_in
  constant _ _ := rfl
  nonexp x _ y _ := embed_le x y
  correct := by
    intro x _ z
    change dist x (extract z) ≤ ((r:ℝ)+1)*dist (embed x) z
    conv_lhs => lhs; rw [← extract_embed x]
    rw [extract,extract,scaled_dist (by positivity)]
    exact mul_le_mul_of_nonneg_left (tail_le _ _) (by positivity)

def loss (r k : ℕ) := cost r 1 (factor r k) (r+1) (r+1)

theorem simplex_orders (r k : ℕ) :
    Comparable (task r) r k ((slice r).law (uniform r)) (loss r k) :=
  chart_slice (chart r) (slice r) (by simp) (by simp) k

theorem simplex_one (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p)
    (b : r ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Query.Worst (task r) k L ε 0 p 1 ∧ size (task r) k L ε 0 p = 1 := by
  have t : 1 ≤ (r:ℝ)+1 := by simp
  have z := zero_lt_one.trans_le t
  have w := (noiseless_one r (div_pos u z) ((div_le_one z).mpr (v.trans t)) l q b).1
  have g : Query.Worst (task r) k L ε 0 p 1 := (chart r).worst (zero_le_one.trans l) z u.le w
  have ne : (task r).domain.Nonempty := ⟨embed 0,embed_in _ (fun _ => ⟨le_rfl,zero_le_one⟩)⟩
  exact ⟨g,single_message g (fun _ h => h.one ne)⟩

end
end Channel.Simplex
