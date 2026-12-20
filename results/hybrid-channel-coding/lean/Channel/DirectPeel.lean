import Channel.DirectChain

/-! Descending correction using the cubical constant-one fillings. -/
namespace Channel.Cubical
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap
open scoped Classical
noncomputable section

variable {n r k m d : ℕ} {Y : Type} {S : Cells Y} {a : ℝ} {F G : Y → Form n r}

def Stops (S : Cells Y) (F : Y → Form n r) (k : ℕ) :=
  ∀ y, k < S.dim y → ∀ u, (grid n r).dim u = S.dim y → F y u = 0

def Bounded (S : Cells Y) (F : Y → Form n r) (a : ℝ) :=
  ∀ y, boxNorm n r (S.dim y) (F y) ≤ a

lemma Map.closed (p : Map S F) (z : Stops S F k) (y : Y) (v : k ≤ S.dim y) :
    ∀ x, (grid n r).dim x = S.dim y+1 → diff (F y) x = 0 := by
  intro x e
  rw [p.commute,Finset.sum_apply]
  exact sum_eq_zero fun w u => z _ (by rw [S.rises u]; omega) _ (e.trans (S.rises u).symm)

lemma Map.point (p : Map S F) (z : Stops S F 0) (w : Bounded S F a) : 1 ≤ a := by
  let x := Classical.arbitrary (Point n r)
  obtain ⟨y,h,e⟩ := exists_ne_zero_of_sum_ne_zero ((p.total x).trans_ne one_ne_zero)
  have t := p.closed z y (Nat.zero_le _)
  have b := w y
  rw [S.bottom h] at t b
  rw [vertex_norm] at b
  simpa only [fun v => const_vertex (F y) t v x,if_neg e,mean_const] using b

structure Fill (S : Cells Y) (F G : Y → Form n r) (k : ℕ) (a : ℝ) : Prop where
  bound : ∀ y, boxNorm n r k (G y) ≤ a
  zero : ∀ y, S.dim y ≠ k+1 → G y = 0
  matchTop : ∀ y, S.dim y = k+1 → ∀ u, (grid n r).dim u = k+1 → diff (G y) u = F y u

lemma Map.choose_fill (p : Map S F) (z : Stops S F (k+1)) (v : Bounded S F a) (b : 0 ≤ a) :
    ∃ G, Fill S F G k a := by
  have t (y : Y) : ∃ g : Form n r, boxNorm n r k g ≤ a ∧
      (S.dim y ≠ k+1 → g = 0) ∧ (S.dim y = k+1 →
      ∀ u, (grid n r).dim u = k+1 → diff g u = F y u) := by
    by_cases h : S.dim y = k+1
    · have c := p.closed z y h.ge
      have q := v y
      rw [h] at c q
      obtain ⟨g,e,w⟩ := box_filling (F y) k c
      exact ⟨g,w.trans q,fun u => (u h).elim,fun _ => e⟩
    exact ⟨0,((box_zero_iff _ _).mpr (by simp)).le.trans b,fun _ => rfl,fun u => (h u).elim⟩
  choose G b e w using t
  exact ⟨G,b,e,w⟩

lemma Fill.vanish (p : Fill S F G k a) (z : Stops S F (k+1)) :
    Stops S (correct S F G) k := by
  intro y t u e
  have q : ∑ v ∈ S.up y, G v = 0 :=
    sum_eq_zero fun v h => p.zero v (by rw [S.rises h]; omega)
  rw [correct,q,add_zero,Pi.add_apply]
  rcases Nat.eq_or_lt_of_le t with w|w
  · rw [p.matchTop y w.symm u (e.trans w.symm),cancel]
  rw [z y w u e,p.zero y (by omega),diff_zero,Pi.zero_apply,zero_add]

lemma Fill.estimate (p : Fill S F G k a) (z : Stops S F (k+1)) (v : Bounded S F a)
    (b : 0 ≤ a) (q : Degree S d) :
    Bounded S (correct S F G) ((d+1:ℝ)*a) := by
  intro y
  by_cases t : k < S.dim y
  · rw [(box_zero_iff _ _).mpr (p.vanish z y t)]
    positivity
  rw [correct,p.zero y (by omega),diff_zero,add_zero]
  refine (box_triangle _ _ _).trans ?_
  rw [add_mul,one_mul,add_comm ((d:ℝ)*a) a]
  refine add_le_add (v _) ((norm_sum _ _ _).trans ?_)
  calc
    _ ≤ ∑ _w ∈ S.up y, a := by
      apply sum_le_sum
      intro w u
      by_cases h : S.dim w = k+1
      · rw [show S.dim y = k by have := S.rises u; omega]
        exact p.bound _
      rw [p.zero w h,(box_zero_iff _ _).mpr (by simp)]
      exact b
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q y) b

theorem Map.lower (p : Map S F) (z : Stops S F k) (v : Bounded S F a)
    (q : Degree S d) (b : 0 ≤ a) : 1 ≤ (d+1:ℝ)^k * a := by
  induction k generalizing F a with
  | zero => simpa using p.point z v
  | succ k ih =>
    obtain ⟨G,u⟩ := p.choose_fill z v b
    have e := p.corrected (G:=G) fun y h => u.zero y (by rw [S.bottom h]; omega)
    rw [pow_succ,mul_assoc]
    exact ih e (u.vanish z) (u.estimate z v b q) (by positivity)

theorem direct_four {f : Box n r → Box m k → Bit} (c : Chain f) :
    ∃ y, 1 ≤ ((↑(2*k:ℕ):ℝ)+1)^k * boxNorm n r ((grid m k).dim y) (fun a => f a y) := by
  have b : univ.Nonempty (α:=Box m k) := ⟨vert (Classical.arbitrary (Point m k)),mem_univ _⟩
  obtain ⟨y,_,q⟩ := exists_max_image univ
    (fun z => boxNorm n r ((grid m k).dim z) (fun a => f a z)) b
  exact ⟨y,(of_chain c).lower (fun y u => ((grid_depth m k y).not_gt u).elim)
    (fun i => q i (mem_univ _)) (grid_degree _ _) (box_nonneg _ _)⟩

end
end Channel.Cubical
