import Channel.Overlap
import Presentation.BoxConverse

/-! A direct estimate in the parity norm. Every contributing lower
corner belongs to at least one of a specified list of lattice balls.
Inactive axes give a width factor. An active axis costs at most one. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {ι : Type} {n r h : ℕ} {S : Finset ι}
    {d : ι → ℕ} {v : ι → Point n r} {f : Box n r → Bit}

def Located (S : Finset ι) (d : ι → ℕ) (v : ι → Point n r) (f : Box n r → Bit) (h : ℕ) :=
  ∀ a, (grid n r).dim a = h → f a ≠ 0 → ∃ i ∈ S, Close (d i) (v i) (left a)

lemma norm_above (f : Box n r → Bit) (g : r < h) : boxNorm n r h f = 0 := by
  induction r generalizing h with
  | zero => cases h with
    | zero => omega
    | succ h => rfl
  | succ r ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    rw [boxNorm]
    simp only [ih _ (show r < j+1 by omega),ih _ (show r < j by omega),mean_const,zero_add]

lemma mean_sum {X : Type} [Fintype X] (g : X → ι → ℝ) (S : Finset ι) :
    mean (fun x => ∑ i ∈ S, g x i) = ∑ i ∈ S, mean (fun x => g x i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

lemma mean_centers (S : Finset ι) (d : ι → ℕ) (c : ι → V n) (b : ι → ℝ)
    (u : ∀ i, 0 ≤ b i) :
    mean (fun w : V n => ∑ i ∈ S.filter (fun i => Gap (d i) (c i) w), b i) ≤
      ∑ i ∈ S, b i * width n (d i) := by
  simp only [sum_filter]
  rw [mean_sum (fun w i => if Gap (d i) (c i) w then b i else 0)]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (indicator_avg (d i) (c i)) (u i))
  rw [mean,← mul_div_assoc,mul_sum]
  simp only [indicator,mul_ite,mul_one,mul_zero,le_refl]

lemma locate_node {c : ι → Point n (r+1)} {g : Box n (r+1) → Bit}
    (t : Located S d c g h) (w : V n) :
    Located (S.filter (fun i => Gap (d i) (c i).2 w)) d (fun i => (c i).1)
      (slice g (atom (node w))) h := by
  intro a e u
  rw [slice_node] at u
  obtain ⟨i,z,v⟩ := t (a,node w) e u
  exact ⟨i,mem_filter.mpr ⟨z,v.2⟩,v.1⟩

lemma locate_path {c : ι → Point n (r+1)} {g : Box n (r+1) → Bit}
    (t : Located S d c g (h+1)) (v w : V n) :
    Located S d (fun i => (c i).1) (slice g (path v w)) h := by
  intro a e u
  obtain ⟨y,_,b⟩ := exists_ne_zero_of_sum_ne_zero u
  cases y with
  | inl i => exact (b (mul_zero _)).elim
  | inr i =>
    have q : (grid n (r+1)).dim (a,link i) = h + 1 := congrArg (· + 1) e
    obtain ⟨j,z,p⟩ := t (a,link i) q (left_ne_zero_of_mul b)
    exact ⟨j,z,p.1⟩

def unitCost (n r h d : ℕ) := (2:ℝ)^r * width n d ^ (r-h)

lemma unit_nonneg (n r h d : ℕ) : 0 ≤ unitCost n r h d :=
  mul_nonneg (by positivity) (pow_nonneg (width_pos _ _).le _)

lemma inactive {c : ι → Point n (r+1)} {g : Box n (r+1) → Bit}
    (b : ∀ w : V n, boxNorm n r h (slice g (atom (node w))) ≤
      ∑ i ∈ S.filter (fun i => Gap (d i) (c i).2 w), unitCost n r h (d i)) :
    mean (fun w : V n => boxNorm n r h (slice g (atom (node w)))) ≤
      ∑ i ∈ S, unitCost n (r+1) h (d i)/2 := by
  rcases le_or_gt h r with t|t
  · refine (mean_mono b).trans ((mean_centers S d (fun i => (c i).2)
      (fun i => unitCost n r h (d i)) (fun _ => unit_nonneg _ _ _ _)).trans_eq ?_)
    apply sum_congr rfl
    intro i _
    rw [unitCost,unitCost,show r+1-h = r-h+1 by omega,pow_succ,pow_succ]
    ring
  simp only [norm_above _ t,mean_const]
  exact sum_nonneg fun _ _ => div_nonneg (unit_nonneg _ _ _ _) (by norm_num)

lemma located_bound (t : Located S d v f h) :
    boxNorm n r h f ≤ ∑ i ∈ S, unitCost n r h (d i) := by
  induction r generalizing h S with
  | zero =>
    cases h with
    | zero =>
      rw [boxNorm]
      split
      · exact sum_nonneg fun _ _ => unit_nonneg _ _ _ _
      next u =>
        obtain ⟨i,g,_⟩ := t () rfl u
        exact (show 1 ≤ unitCost n 0 0 (d i) by simp [unitCost]).trans
          (single_le_sum (f:=fun i => unitCost n 0 0 (d i)) (fun _ _ => unit_nonneg _ _ _ _) g)
    | succ h => exact sum_nonneg fun _ _ => unit_nonneg _ _ _ _
  | succ r ih =>
    have a := inactive (c:=v) (g:=f) (S:=S) (d:=d) (h:=h) (fun w => ih (locate_node t w))
    cases h with
    | zero =>
      rw [boxNorm]
      exact a.trans (sum_le_sum fun _ _ => half_le_self (unit_nonneg _ _ _ _))
    | succ h =>
      have b (v' w : V n) := ih (locate_path t v' w)
      have u := mean_mono fun w => mean_mono fun v' => b v' w
      rw [mean_const,mean_const] at u
      rw [boxNorm]
      refine (add_le_add a u).trans_eq ?_
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [unitCost,Nat.succ_sub_succ_eq_sub,pow_succ (2:ℝ)]
      ring

end
end Channel.Overlap
