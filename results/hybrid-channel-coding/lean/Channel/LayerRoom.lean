import Channel.Middle
import Channel.QueryFrame

/-! A sum reading determines the size of a feasible subset of
high coordinates. Every equality at the layer threshold or at a
coordinate threshold is assigned to an allowed bin. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {a ε : ℝ} {x : Vec n}

open Presentation.Mesh MeasureTheory

def layer (n : ℕ) (a s : ℝ) := min n ⌊s / a⌋₊

def upperSet (x : Vec n) (a : ℝ) := univ.filter fun i => a < x i

def allowed (x : Vec n) (a : ℝ) := univ.filter fun i => 1-a ≤ x i

def representative (S : Finset (Fin n)) (ε : ℝ) : Vec n :=
  fun i => if i ∈ S then 1-ε else ε

lemma nesting (p : 0 < n) (b : (n:ℝ) ≤ (n+1:ℝ)*a) :
    upperSet x a ⊆ allowed x a := by
  have v : (1:ℝ) ≤ n := by exact_mod_cast p
  have t : 1-a ≤ a := by nlinarith
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,t.trans (mem_filter.mp h).2.le⟩

lemma high_count (u : 0 < a) (v : Cube x) :
    (upperSet x a).card ≤ layer n a (∑ i, x i) := by
  refine le_min (by simpa using card_le_univ (upperSet x a)) (Nat.le_floor ?_)
  rw [le_div_iff₀ u]
  calc
    _ = ∑ _i ∈ upperSet x a, a := by simp
    _ ≤ ∑ i ∈ upperSet x a, x i := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (v i).1

lemma low_room (u : 0 < a) (v : Cube x) (b : (n:ℝ) ≤ (n+1:ℝ)*a) :
    layer n a (∑ i, x i) ≤ (allowed x a).card := by
  let S := allowed x a
  by_contra! h
  change S.card < min n ⌊(∑ i, x i) / a⌋₊ at h
  have t := (lt_min_iff.mp h).1
  have g : (S.card:ℝ)+1 ≤ (∑ i, x i)/a := by
    have e : S.card+1 ≤ ⌊(∑ i, x i)/a⌋₊ := (lt_min_iff.mp h).2
    have j := (Nat.cast_le (α:=ℝ)).mpr e
    push_cast at j
    exact j.trans (Nat.floor_le (div_nonneg (sum_nonneg fun i _ => (v i).1) u.le))
  rw [le_div_iff₀ u] at g
  have w : (Sᶜ : Finset (Fin n)).Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin]
    omega
  have f : (∑ i ∈ Sᶜ, x i) < ∑ _i ∈ Sᶜ, (1-a) := by
    apply sum_lt_sum_of_nonempty w
    exact fun i h => lt_of_not_ge fun y =>
      mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,y⟩)
  have e := sum_le_sum (s:=S) (f:=x) (g:=fun _ => (1:ℝ)) (fun i _ => (v i).2)
  have y := sum_add_sum_compl S x
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub t.le] at f
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  nlinarith

lemma fill (p : 0 < n) (u : 0 < ε) (v : Cube x) (b : (n:ℝ) ≤ (n+1:ℝ)*(2*ε)) :
    ∃ S : Finset (Fin n), S.card = layer n (2*ε) (∑ i, x i) ∧
      Within ε x (representative S ε) := by
  have t : 0 < 2*ε := by positivity
  obtain ⟨S,h,g,w⟩ := exists_subsuperset_card_eq (nesting (x:=x) p b)
    (high_count t v) (low_room t v b)
  refine ⟨S,w,fun i => ?_⟩
  obtain ⟨j,k⟩ := v i
  unfold representative
  split
  next y =>
    have f := (mem_filter.mp (g y)).2
    constructor <;> linarith
  next y =>
    have f : x i ≤ 2*ε := le_of_not_gt fun f => y (h (mem_filter.mpr ⟨mem_univ _,f⟩))
    constructor <;> linarith

end
end Channel.Harper
