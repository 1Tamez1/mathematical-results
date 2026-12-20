import Channel.FineLabels

/-! Section 5 with its original mesh, translated samples and labels.
Every constant is displayed and no asymptotic or typical-grid hypothesis
is required. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r k M : ℕ} {L ε δ p : ℝ} {C : RealCode r k M L}

def goodCost (r k M : ℕ) (ε : ℝ) (i : ℕ) :=
  (M:ℝ) * (k+k+1:ℝ)^k * (k+2:ℝ)^r * (5*ε)^(r-i)

def badCost (n r k : ℕ) (p : ℝ) (i : ℕ) :=
  (mult k:ℝ) * (k+2:ℝ)^r * p * ((n+1:ℕ):ℝ)^i

lemma section_grid (n : ℕ) (t : Pass C (uniform r) ε δ p) :
    ∃ (u : Vec r) (v : u ∈ little n r), (shiftedCode C v).Reliable n ε δ p := by
  obtain ⟨_,E,h,b,g⟩ := t
  obtain ⟨u,v,z⟩ := choose_translate n h b
  let D := univ.filter (fun i : Point n r => u ∈ pulls E i)
  refine ⟨u,v,D,(div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ)^r)).mpr z,?_⟩
  intro i hi
  refine shifted_good v i (g _ ?_ (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)))
  rw [← slide_sample v]
  exact slide_cube v (sample_cube i)

lemma five_bounds {m : ℕ} (h : k ≤ r)
    (A : Encoder n r m k (radius ε n) (colors M k))
    (t : fraction n r A.bad.card ≤ p) (e : 0 < ε) (a : 1 ≤ ε * (n+1:ℕ)) :
    Bounds (extend A.send) (goodCost r k M ε) A.localCharge ∧
    ByDegree (Presentation.Mesh.grid m k) A.localCharge (badCost n r k p) := by
  constructor
  · intro y
    refine (covered_boxes A y).trans (add_le_add ?_ le_rfl)
    have g := standard_estimate (M:=colors M k) (r:=r) (width_control a e)
      (grid_depth m k y)
    simpa only [colors_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,goodCost] using g
  intro i
  by_cases q : i ≤ k
  · exact (A.by_degree i).trans (sparse_estimate t q (q.trans h))
  have z : (univ.filter (fun y => (Presentation.Mesh.grid m k).dim y = i)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y b
    exact q ((mem_filter.mp b).2 ▸ grid_depth m k y)
  rw [z,sum_empty]
  have w : 0 ≤ p := (by unfold fraction; positivity : 0 ≤ fraction n r A.bad.card).trans t
  unfold badCost
  positivity

theorem lemma_five (h : k ≤ r) (l : 1 ≤ L) (d : 0 < δ) (e : δ ≤ ε)
    (s : (n+1:ℕ) = ⌈4*L/δ⌉₊) (t : Pass C (uniform r) ε δ p) :
    (⌊2/δ⌋₊:ℝ) ≤ 3/δ ∧
    ∃ (u : Vec r) (v : u ∈ little n r) (β : Box ⌊2/δ⌋₊ k → ℝ),
      let F := extend (labels (shiftedCode C v) n δ)
      Chain F ∧ Bounds F (goodCost r k M ε) β ∧
      (∀ y, 0 ≤ β y) ∧ ByDegree (Presentation.Mesh.grid ⌊2/δ⌋₊ k) β (badCost n r k p) := by
  have b : 4*L/δ ≤ (n+1:ℕ) := by rw [s]; exact Nat.le_ceil _
  have j := (div_le_iff₀' d).mp b
  have a : 1 ≤ ε * (n+1:ℕ) := by
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (n+1))]
  obtain ⟨u,v,g⟩ := section_grid n t
  obtain ⟨A,z,c⟩ := colored_encoder _ g d b l
  obtain ⟨w,q⟩ := five_bounds h A c (d.trans_le e) a
  refine ⟨(Nat.floor_le (by positivity : 0 ≤ 2/δ)).trans
    (div_le_div_of_nonneg_right (by norm_num) d.le),u,v,A.localCharge,
    chain_extension _,?_,fun _ => mul_nonneg (by positivity) (rate_nonneg _ _ _ _),q⟩
  rwa [z] at w

lemma five_labels (u : Vec r) (v : u ∈ little n r) (x : Point n r) (i : Fin k)
    (C : RealCode r k M L) (δ : ℝ) :
    (coord (labels (shiftedCode C v) n δ x) i).val = ⌊2*C.analog (u+sample x) i/δ⌋₊ := by
  rw [labels,quant,coord_pack]
  change ⌊C.analog (slide u (sample x)) i * (2/δ)⌋₊ = _
  rw [slide_sample v,← mul_div_assoc,mul_comm]

theorem continuum_overlap (h : k ≤ r) (l : 1 ≤ L) (d : 0 < δ) (e : δ ≤ ε)
    (s : (n+1:ℕ) = ⌈4*L/δ⌉₊) (t : Pass C (uniform r) ε δ p)
    {R : ℕ → ℕ} {b : ℕ} (sc : Scales R b) (pb : 0 < b) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k (goodCost r k M ε) R +
      errorCost ⌊2/δ⌋₊ k (badCost n r k p) R) := by
  obtain ⟨_,u,v,β,w,c,f,q⟩ := lemma_five h l d e s t
  have x := d.trans_le e
  exact finite_overlap w c (fun _ => by unfold goodCost; positivity) f q sc pb

end
end Channel.Overlap
