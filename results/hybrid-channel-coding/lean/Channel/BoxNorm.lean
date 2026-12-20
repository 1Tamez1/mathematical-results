import Channel.Pull

/-! The cubical parity norm, one summand per active set of axes. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section
variable {n r : ℕ}

/-- An inactive axis uses a single uniform node. An active axis uses two
independent endpoints and the parity of the edges between them. The plus
sign between the branches sums over axis sets without normalization. -/
def boxNorm (n : ℕ) : (r : ℕ) → ℕ → (Box n r → Bit) → ℝ
  | 0, 0, f => if f () = 0 then 0 else 1
  | 0, _+1, _ => 0
  | r+1, 0, f =>
    mean (fun w : V n => boxNorm n r 0 (slice f (atom (node w))))
  | r+1, h+1, f =>
    mean (fun w : V n => boxNorm n r (h+1) (slice f (atom (node w)))) +
    mean (fun w : V n => mean (fun v : V n =>
      boxNorm n r h (slice f (path v w))))

lemma pull_mass_one (f : Box n (r+1) → Bit) :
    mass 1 (pull f) =
    mean (fun w : V n => mass 1 (pull (slice f (atom (node w))))) := by
  change mean (fun z : Point n r × V n => if pull f [z] = 0 then 0 else 1) = _
  rw [mean_prod]
  simp only [pull_vertex]
  congr 1
  funext w
  change _ = mean (fun x : Point n r =>
    if pull (slice f (atom (node w))) [x] = 0 then 0 else 1)
  simp only [pull_vertex,slice_node]
  rfl

lemma two_last (h : ℕ) (g : Co (Point n r)) :
    mean (fun z => mean (fun y =>
      mass h (fun s => g (s ++ [y,z])))) = mass (h+2) g := by
  rw [mass_last (h+1)]
  congr 1
  funext z
  rw [mass_last]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

lemma product_tail (h : ℕ) (f : Box n (r+1) → Bit)
    (w v : V n) (z y : Point n r) :
    mass h (fun s : List (Point n r × V n) => pull f (s ++ [(y,v),(z,w)])) ≤
      mass h (fun s => pull (slice f (atom (node w))) (s ++ [y,z])) +
      mass h (fun s => pull (slice f (path v w)) (s ++ [y])) := by
  simp only [pull_split]
  refine le_trans (mass_add h
    (fun s : List (Point n r × V n) =>
      pull (slice f (atom (node w))) (s.map Prod.fst ++ [y,z]))
    (fun s : List (Point n r × V n) =>
      pull (slice f (path v w)) (s.map Prod.fst ++ [y]))) ?_
  rw [mass_proj h (Y:=V n) (fun s => pull (slice f (atom (node w))) (s ++ [y,z])),
    mass_proj h (Y:=V n) (fun s => pull (slice f (path v w)) (s ++ [y]))]

lemma pull_mass_step (h : ℕ) (f : Box n (r+1) → Bit) :
    mass (h+2) (pull f) ≤
    mean (fun w : V n => mass (h+2) (pull (slice f (atom (node w))))) +
    mean (fun w : V n => mean (fun v : V n =>
      mass (h+1) (pull (slice f (path v w))))) := by
  rw [last_pair (X:=Point n r) (Y:=V n)]
  have p := mean_mono fun w => mean_mono fun v => mean_mono fun z =>
    mean_mono fun y => product_tail h f w v z y
  refine p.trans_eq ?_
  simp only [mean_add,mean_const,two_last,← mass_last]

lemma point_mass (f : Box n 0 → Bit) (h : ℕ) :
    mass (h+1) (pull f) = boxNorm n 0 h f := by
  cases h with
  | zero =>
    change mean (fun z : Unit => if pull f [z] = 0 then 0 else 1) = _
    simp only [pull_vertex,vert,mean_const,boxNorm]
  | succ h =>
    rw [boxNorm,← mass_zero (X:=Point n 0) (h+2)]
    refine mass_congr fun s len => ?_
    rw [pull_at]
    apply sum_eq_zero
    intro a _
    have q : prism s a = 0 := by
      by_contra v
      have g := prism_dim v
      rw [len] at g
      have e := grid_depth n 0 a
      omega
    rw [q,mul_zero]

/-- Comparison with the tuple norm in the finite obstruction. This holds
for arbitrary coefficient functions, without a positivity or support bound. -/
theorem mass_le_boxNorm (f : Box n r → Bit) (h : ℕ) :
    mass (h+1) (pull f) ≤ boxNorm n r h f := by
  induction r generalizing h with
  | zero => exact (point_mass f h).le
  | succ r ih =>
    cases h with
    | zero =>
      rw [pull_mass_one,boxNorm]
      exact mean_mono fun _ => ih _ _
    | succ h =>
      rw [boxNorm]
      exact (pull_mass_step h f).trans (add_le_add (mean_mono fun _ => ih _ _)
        (mean_mono fun _ => mean_mono fun _ => ih _ _))

end
end Channel.Overlap

