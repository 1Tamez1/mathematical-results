import Channel.ScalarPacket
import Channel.ScalarReuse

/-! A prescribed uniform family. Only d shifted axes can cause
failures. Transmit the rest of the input by ordinary digital bins. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d n m t P S M B : ℕ} {ε δ p : ℝ} {ω : ℝ → ℝ}

lemma scheduled (s : Shape ω) (z : 0 < n) (g : 1 ≤ n*ε)
    (v : 0 < S) (a : 0 < P) (o : 0 < d) (h : (d:ℝ) ≤ p*P) (u : 2*(d:ℝ) ≤ p*S) :
    Family (d+1) ω ε δ p (symbols (δ * gain n d S ω)) P := by
  haveI : Nonempty (Fin d) := ⟨⟨0,o⟩⟩
  refine ⟨a,fun i => device s z v (choice v i) δ,
    fun i => {x | height n (phase (choice v i)) (sub x) ≤ margin n S},
    fun i => trouble z d (choice v i),fun i x q b =>
      success s z v _ g q (lt_of_not_ge b),?_⟩
  intro x _
  exact reuse v h u (fun j => height n (phase j) (sub x) ≤ margin n S)
    (seed_count z (sub x) S)

def last (m t : ℕ) (x : Vec (m+t)) : Vec t := fun i => x (i.natAdd m)

lemma take_meas (m t : ℕ) : Measurable (project m t) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i.castAdd t)

lemma last_meas (m t : ℕ) : Measurable (last m t) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i.natAdd m)

lemma reduce (s : Shape ω) {f : Vec m → Vec 1} (h : Controlled ω f) (t : ℕ) :
    Controlled ω (f ∘ project m t) := by
  intro x y u v i
  have a : Cube (project m t x) := fun j => u _
  have b : Cube (project m t y) := fun j => v _
  have q : dist (project m t x) (project m t y) ≤ dist x y :=
    (within_dist dist_nonneg).mp (fun j =>
      ((within_dist dist_nonneg).mpr (le_refl (dist x y))) (j.castAdd t))
  have g := s.mono ⟨dist_nonneg,cube_dist a b⟩ ⟨dist_nonneg,cube_dist u v⟩ q
  exact ⟨(h a b i).1.trans (add_le_add le_rfl g),(h a b i).2.trans (add_le_add le_rfl g)⟩

def pad (s : Shape ω) (C : Code m M ω) (l : Vec t → Fin B) (k : Fin B → Vec t)
    (b : Measurable l) : Code (m+t) (M*B) ω where
  analog := C.analog ∘ project m t
  digital x := Seed.radix M B (C.digital (project m t x),l (last m t x))
  decode i y := Fin.addCases (C.decode ((Seed.radix M B).symm i).1 y)
    (k ((Seed.radix M B).symm i).2)
  bounded := fun _ h => C.bounded fun j => h _
  control := reduce s C.control t
  tag := (show Measurable (Seed.radix M B) from Measurable.of_discrete).comp
    ((C.tag.comp (take_meas m t)).prodMk (b.comp (last_meas m t)))
  table := by
    apply measurable_from_prod_countable_right
    intro i
    apply measurable_pi_lambda
    intro j
    cases j using Fin.addCases with
    | left j =>
      simp only [Function.uncurry,Fin.addCases_left]
      exact (measurable_pi_apply j).comp
        (C.table.comp ((measurable_const (a:=((Seed.radix M B).symm i).1)).prodMk measurable_id))
    | right j =>
      simp only [Function.uncurry,Fin.addCases_right]
      exact measurable_const

theorem append (s : Shape ω) (u : 0 < ε) (t : ℕ)
    (g : Family m ω ε δ p M P) :
    Family (m+t) ω ε δ p (M * Digital.count t ε) P := by
  obtain ⟨a,F,E,b,h,q⟩ := g
  obtain ⟨l,k,j,c⟩ := Digital.labels t u
  refine ⟨a,fun i => pad s (F i) l k j,fun i => project m t ⁻¹' E i,
    fun i => take_meas m t (b i),?_,fun x v => q _ (fun j => v _)⟩
  intro i x v w y z r
  have t₁ := h i (project m t x) (fun j => v _) w y z
  have t₂ := c (last m t x) (fun j => v _)
  cases r using Fin.addCases with
  | left r => simp only [pad,Equiv.symm_apply_apply,Fin.addCases_left]; exact t₁ r
  | right r => simp only [pad,Equiv.symm_apply_apply,Fin.addCases_right]; exact t₂ r

end
end Channel.Modulus.Seeded
