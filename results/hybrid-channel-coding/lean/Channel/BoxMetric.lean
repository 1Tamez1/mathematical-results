import Channel.BoxCover

/-! The cubical parity functional is a norm on cochains of each
fixed degree. Degenerate intervals receive their full sampling weight. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {n r h : ℕ}

lemma mean_mul (a : ℝ) (f : X → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

lemma mean_nonneg {f : X → ℝ} (t : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg (fun x _ => t x)) (by positivity)

lemma mean_zero_at [Nonempty X] {f : X → ℝ} (t : ∀ i, 0 ≤ f i) (z : mean f = 0)
    (x : X) : f x = 0 := by
  have p := (card_pos (X:=X)).ne'
  have e := (div_eq_zero_iff.mp z).resolve_right p
  exact le_antisymm ((single_le_sum (fun i _ => t i) (mem_univ x)).trans_eq e) (t x)

lemma mean_choice [Nonempty X] (f : X → ℝ) : ∃ i, f i ≤ mean f := by
  obtain ⟨i,_,g⟩ := exists_min_image univ f univ_nonempty
  have w := mean_mono (f:=fun _ : X => f i) (fun j => g j (mem_univ _))
  rw [mean_const] at w
  exact ⟨i,w⟩

lemma slice_atom (f : Box n (r+1) → Bit) (b : PathCell n) (a : Box n r) :
    slice f (atom b) a = f (a,b) := by
  simp [slice,atom]

lemma slice_add (f g : Box n (r+1) → Bit) (b : PathCell n → Bit) :
    slice (f+g) b = slice f b + slice g b := by
  funext a
  simp [slice,add_mul,sum_add_distrib]

lemma slice_sum (f : Box n (r+1) → Bit) (b c : PathCell n → Bit) :
    slice f (b+c) = slice f b + slice f c := by
  funext a
  simp [slice,mul_add,sum_add_distrib]

lemma path_edge (i : Fin n) : path i.succ i.castSucc = atom (link i) := by
  funext b
  cases b with
  | inl v => simp [path,atom,link]
  | inr j => simp [path,span_simple,atom,link]

lemma box_nonneg (f : Box n r → Bit) (h : ℕ) : 0 ≤ boxNorm n r h f := by
  induction r generalizing h with
  | zero =>
    cases h <;> simp [boxNorm]
    split <;> norm_num
  | succ r ih =>
    cases h with
    | zero => rw [boxNorm]; exact mean_nonneg fun w => ih _ _
    | succ h =>
      rw [boxNorm]
      exact add_nonneg (mean_nonneg fun _ => ih _ _)
        (mean_nonneg fun _ => mean_nonneg fun _ => ih _ _)

lemma box_triangle (f g : Box n r → Bit) (h : ℕ) :
    boxNorm n r h (f+g) ≤ boxNorm n r h f + boxNorm n r h g := by
  induction r generalizing h with
  | zero =>
    cases h with
    | zero =>
      simp only [boxNorm,Pi.add_apply]
      split_ifs <;> norm_num
      all_goals simp_all
    | succ h => simp [boxNorm]
  | succ r ih =>
    cases h with
    | zero =>
      simp only [boxNorm,slice_add,← mean_add]
      exact mean_mono fun _ => ih _ _ _
    | succ h =>
      rw [boxNorm,boxNorm,boxNorm,add_add_add_comm]
      apply add_le_add
      · simp only [slice_add,← mean_add]
        exact mean_mono fun _ => ih _ _ _
      simp only [slice_add,← mean_add]
      exact mean_mono fun _ => mean_mono fun _ => ih _ _ _

theorem box_zero_iff (f : Box n r → Bit) (h : ℕ) :
    boxNorm n r h f = 0 ↔ ∀ a, (grid n r).dim a = h → f a = 0 := by
  refine ⟨?_,fun z => ?_⟩
  · induction r generalizing h with
    | zero =>
      cases h with
      | zero =>
        intro t a _
        cases a
        simpa [boxNorm] using t
      | succ h => simp [grid,point]
    | succ r ih =>
      intro e
      cases h with
      | zero =>
        rw [boxNorm] at e
        rintro ⟨a,(i|j)⟩ ha
        · rw [← slice_atom f]
          exact ih _ _ (mean_zero_at (fun _ => box_nonneg _ _) e i) a ha
        change (grid n r).dim a + 1 = 0 at ha
        omega
      | succ h =>
        rw [boxNorm] at e
        have v := mean_nonneg (f:=fun w : V n =>
          boxNorm n r (h+1) (slice f (atom (node w)))) (fun _ => box_nonneg _ _)
        have u := mean_nonneg (f:=fun w : V n => mean (fun y : V n =>
          boxNorm n r h (slice f (path y w)))) (fun _ => mean_nonneg fun _ => box_nonneg _ _)
        obtain ⟨e1,e2⟩ := (add_eq_zero_iff_of_nonneg v u).mp e
        rintro ⟨a,(i|j)⟩ ha
        · rw [← slice_atom f]
          exact ih _ _ (mean_zero_at (fun _ => box_nonneg _ _) e1 i) a ha
        have ep := mean_zero_at (fun _ => mean_nonneg fun _ => box_nonneg _ _) e2 j.castSucc
        have b := mean_zero_at (fun _ => box_nonneg _ _) ep j.succ
        rw [path_edge] at b
        change (grid n r).dim a + 1 = h+1 at ha
        rw [← slice_atom f]
        exact ih _ _ b a (Nat.succ.inj ha)
  have c : Located (n:=n) (r:=r) (∅ : Finset Unit) (fun _ => 0)
      (fun _ => Classical.arbitrary _) f h := fun a b u => (u (z a b)).elim
  exact le_antisymm (by simpa using located_bound c) (box_nonneg _ _)

lemma vertex_norm (f : Box n r → Bit) :
    boxNorm n r 0 f = mean (fun z : Point n r => if f (vert z) = 0 then 0 else 1) := by
  induction r with
  | zero =>
    change _ = mean (fun _ : Unit => if f () = 0 then 0 else 1)
    rw [mean_const]
    rfl
  | succ r ih =>
    change _ = mean (fun z : Point n r × V n => if f (vert z.1,node z.2) = 0 then 0 else 1)
    rw [mean_prod,boxNorm]
    simp only [ih,slice_node]

end
end Channel.Overlap
