import Channel.SeedDigit
import Channel.SeedConverse

/-! Read any surviving column. Only the column index and the unused
tail are digital. The continuous coordinate is present in every column. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Ray
open scoped Classical
noncomputable section

variable {d m k n B : ℕ} {a s ε δ L t : ℝ}

def head (d m : ℕ) (x : Vec (d+(m+1))) : Vec d := project d (m+1) x

def center (d m : ℕ) (x : Vec (d+(m+1))) : ℝ := x ((0 : Fin (m+1)).natAdd d)

def rest (d m : ℕ) (x : Vec (d+(m+1))) : Vec m := fun i => x (i.succ.natAdd d)

def group (x : Vec d) (u : ℝ) (y : Vec m) : Vec (d+(m+1)) :=
  Fin.addCases x (Fin.cons u y)

lemma head_meas (d m : ℕ) : Measurable (head d m) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i.castAdd (m+1))

lemma rest_meas (d m : ℕ) : Measurable (rest d m) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i.succ.natAdd d)

lemma group_meas {α : Type} [MeasurableSpace α] {x : α → Vec d} {u : α → ℝ} {y : α → Vec m}
    (l : Measurable x) (t : Measurable u) (b : Measurable y) :
    Measurable (fun z => group (x z) (u z) (y z)) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.addCases with
  | left i => simp only [group,Fin.addCases_left]; exact (measurable_pi_apply i).comp l
  | right i =>
    cases i using Fin.cases with
    | zero => simp only [group,Fin.addCases_right,Fin.cons_zero]; exact t
    | succ i =>
      simp only [group,Fin.addCases_right,Fin.cons_succ]
      exact (measurable_pi_apply i).comp b

lemma group_close {x : Vec (d+(m+1))} {y : Vec d} {u : ℝ} {z : Vec m}
    (l : Within ε (head d m x) y)
    (t : center d m x ≤ u+ε ∧ u ≤ center d m x+ε)
    (b : Within ε (rest d m x) z) :
    Within ε x (group y u z) := by
  intro i
  cases i using Fin.addCases with
  | left i => simp only [group,Fin.addCases_left]; exact l i
  | right i =>
    cases i using Fin.cases with
    | zero => simp only [group,Fin.addCases_right,Fin.cons_zero]; exact t
    | succ i => simp only [group,Fin.addCases_right,Fin.cons_succ]; exact b i

def radix (k B : ℕ) : Fin k × Fin B ≃ Fin (k*B) :=
  Fintype.equivFinOfCardEq (by simp)

variable [Nonempty (Fin d)]

def device (n : ℕ) (A : Fin k → ℝ) (f : 0 ≤ s) (j : s ≤ 1) (b : 0 < n) (l : 1 ≤ L)
    (pick : Vec d → Fin k) (tag : Vec m → Fin B) (read : Fin B → Vec m) :
    RealCode (d+(m+1)) k (k*B) L where
  analog x i := column n (A i) s (head d m x) (center d m x)
  bounded := by
    intro x h i
    have q := column_bounds b (A i) f (head d m x)
      (show 0 ≤ center d m x from (h _).1)
    exact ⟨q.1,q.2.trans (height_box b _ _).2⟩
  lip := by
    intro x y w hx hy u g i
    have h : Within w (head d m x) (head d m y) := fun r => g (r.castAdd (m+1))
    have v := g ((0 : Fin (m+1)).natAdd d)
    have z := le_mul_of_one_le_left u l
    exact ⟨(column_move b (A i) f j (hy _).1 u h v.1).trans (add_le_add le_rfl z),
      (column_move b (A i) f j (hx _).1 u (fun r => (h r).symm) v.2).trans (add_le_add le_rfl z)⟩
  digital x := radix k B (pick (head d m x),tag (rest d m x))
  decode w z :=
    let a := (radix k B).symm w
    group (corner n (A a.1) (invert n d (extract s (z a.1)))) (part s (z a.1)) (read a.2)

variable {A : Fin k → ℝ} {f : 0 ≤ s} {j : s ≤ 1} {b : 0 < n} {l : 1 ≤ L}
    {pick : Vec d → Fin k} {tag : Vec m → Fin B} {read : Fin B → Vec m}

lemma device_legal (c : Measurable pick) (e : Measurable tag) :
    Legal (device n A f j b l pick tag read) := by
  refine ⟨(show Measurable (radix k B) from Measurable.of_discrete).comp
    ((c.comp (head_meas d m)).prodMk (e.comp (rest_meas d m))),?_⟩
  apply measurable_from_prod_countable_right
  intro w
  let i := ((radix k B).symm w).1
  have v : Measurable (fun z : Vec k => z i) := measurable_pi_apply i
  have u : Measurable (fun a : ℕ => corner n (A i) (invert n d a)) := Measurable.of_discrete
  exact group_meas (u.comp ((extract_meas s).comp v)) ((part_meas s).comp v)
    (show Measurable (fun _ : Vec k => read ((radix k B).symm w).2) from measurable_const)

lemma device_good (g : 1 ≤ n*ε) (e : ε ≤ 1) (v : 0 < s) (h : δ ≤ s*ε/4)
    (p : ∀ i, 0 ≤ A i ∧ A i < 1/2)
    (t : ∀ y, Cube y → Within ε y (read (tag y)))
    {x : Vec (d+(m+1))} (c : Cube x)
    (q : s * (2 * ((n+1:ℕ):ℝ)^d) ≤ height n (A (pick (head d m x))) (head d m x)) :
    (device n A f j b l pick tag read).Good ε δ x := by
  intro z hz
  let i := pick (head d m x)
  obtain ⟨a₁,a₂⟩ := hz i
  obtain ⟨w,o⟩ := column_decode b g e v (p i)
    (show Cube (head d m x) from fun u => c _) (show 0 ≤ center d m x ∧ center d m x ≤ 1 from c _)
    q h a₁ a₂
  simp only [device,Equiv.symm_apply_apply]
  exact group_close w o (t _ (fun u => c _))

end
end Channel.Seed
