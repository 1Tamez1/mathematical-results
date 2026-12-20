import Channel.SelectSeed

/-! Finite upper bounds on longer and longer prefixes force
subsequential compactness, including for points in the closures of
the corresponding images. No compactness of the ambient space is needed. -/
namespace Channel.Hull
open MeasureTheory PiNat Filter Set
open scoped Classical Topology
noncomputable section

variable {Z : Type*} [MetricSpace Z] {f : Seq → Z}

def box : List ℕ → Set Seq
  | [] => univ
  | b::a => {v | v ∈ box a ∧ v a.length ≤ b}

lemma box_iff (w v : Seq) (n : ℕ) :
    v ∈ box (res w n) ↔ ∀ i < n, v i ≤ w i := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    rw [res_succ,box,mem_setOf,ih,res_length,Nat.forall_lt_succ_right]

lemma box_split (a : List ℕ) : box a = ⋃ b, box (b::a) := by
  ext v
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨v a.length,h,le_rfl⟩
  intro h
  obtain ⟨b,t⟩ := mem_iUnion.mp h
  exact t.1

lemma box_mono (a : List ℕ) : Monotone (fun b => box (b::a)) :=
  fun _ _ g _ h => ⟨h.1,h.2.trans g⟩

lemma box_anti (w : Seq) : Antitone (fun n => box (res w n)) := by
  intro n m h v t
  exact (box_iff w v n).mpr fun i g => (box_iff w v m).mp t i (g.trans_le h)

lemma prefix_cluster {v : ℕ → Seq} (w : Seq) (h : ∀ n, v n ∈ box (res w n)) :
    ∃ (y : Seq) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 y) := by
  let T (i : ℕ) := Iic (w i)
  let u (n i : ℕ) := min (v n i) (w i)
  have c : IsCompact (univ.pi T) := isCompact_univ_pi fun i => (finite_Iic (w i)).isCompact
  have b (n) : u n ∈ univ.pi T := fun i _ => min_le_right (v n i) (w i)
  obtain ⟨y,_,φ,g,t⟩ := c.tendsto_subseq b
  refine ⟨y,φ,g,tendsto_pi_nhds.mpr fun i => ?_⟩
  refine (tendsto_pi_nhds.mp t i).congr' ?_
  filter_upwards [g.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
  exact min_eq_left ((box_iff w _ _).mp (h (φ n)) i hn)

def shell (f : Seq → Z) (w : Seq) (n : ℕ) := closure (f '' box (res w n))

lemma shell_anti (f : Seq → Z) (w : Seq) : Antitone (shell f w) :=
  fun _ _ g => closure_mono (image_mono (box_anti w g))

theorem shell_cluster (hf : Continuous f) {w : Seq} {x : ℕ → Z}
    (h : ∀ n, x n ∈ shell f w n) :
    ∃ (v : Seq) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 (f v)) := by
  have pick (n : ℕ) : ∃ v, v ∈ box (res w n) ∧ dist (x n) (f v) < 1/((n:ℝ)+1) := by
    obtain ⟨_,⟨v,u,rfl⟩,q⟩ := Metric.mem_closure_iff.mp (h n) (1/((n:ℝ)+1)) (by positivity)
    exact ⟨v,u,q⟩
  choose v u q using pick
  obtain ⟨t,φ,g,z⟩ := prefix_cluster w u
  have b : Tendsto (f ∘ v ∘ φ) atTop (𝓝 (f t)) := (hf.tendsto t).comp z
  have a : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp g.tendsto_atTop
  have l := a.add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [zero_add] at l
  exact ⟨t,φ,g,tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => dist_nonneg) fun n => (dist_triangle _ (f (v (φ n))) _).trans
        (add_le_add (q (φ n)).le le_rfl))⟩

lemma shell_limit (hf : Continuous f) {w : Seq} {z : Z}
    (h : ∀ n, z ∈ shell f w n) : z ∈ range f := by
  obtain ⟨v,φ,_,q⟩ := shell_cluster (x:=fun _ => z) hf h
  exact ⟨v,tendsto_nhds_unique q tendsto_const_nhds⟩

end
end Channel.Hull
