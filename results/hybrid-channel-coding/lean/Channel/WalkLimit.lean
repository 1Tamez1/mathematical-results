import Channel.Walk

/-! Compactness fixes a single pair of opposite endpoints admitting
arbitrarily fine walks in arbitrarily thin inverse images. -/
namespace Channel.Crossing
open Presentation.Mesh Filter Topology
open scoped Classical
noncomputable section

variable {r k : ℕ} {u : ℝ} {f : Vec r → Vec k}
    {x y : Vec r} {i : Fin r}

def Joined (f : Vec r → Vec k) (x y : Vec r) :=
  ∀ u : ℝ, 0 < u → Walk (tube f (f x) u) u x y

lemma Approx.enlarge {a b : Vec r} (t : Approx f u i a b) {d : ℝ}
    (z : 0 < d) (p : Cube x) (q : Cube y) (e : f y = f x)
    (j : u < d/2) (l : dist a x < d) (s : dist b y < d) (h : dist (f a) (f x) < d/2) :
    Walk (tube f (f x) d) d x y := by
  have g : tube f (f a) u ⊆ tube f (f x) d := by
    intro w w'
    exact ⟨w'.1,(dist_triangle _ (f a) _).trans (by linarith [w'.2])⟩
  have v : Walk (tube f (f x) d) d a b :=
    Relation.ReflTransGen.mono (fun _ _ h' =>
      ⟨g h'.1,g h'.2.1,h'.2.2.trans (by linarith)⟩) t.join
  exact Relation.ReflTransGen.tail
    (Relation.ReflTransGen.head ⟨⟨p,by simpa using z.le⟩,
      ⟨t.start,by linarith⟩,by rw [dist_comm]; exact l.le⟩ v)
    ⟨g ⟨t.finish,t.close⟩,⟨q,by simpa [e] using z.le⟩,s.le⟩

lemma continuous_limit (c : ContinuousOn f (unitBox r)) {a : ℕ → Vec r} (v : Cube x)
    (u : ∀ n, Cube (a n)) (s : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => f (a n)) atTop (𝓝 (f x)) :=
  (c x v).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨s,Eventually.of_forall u⟩)

theorem endpoints_of_limit (c : ContinuousOn f (unitBox r)) (p : Cube x) (q : Cube y)
    {a b : ℕ → Vec r} {s : ℕ → Fin r} {d : ℕ → ℝ}
    (h : ∀ n, Approx f (d n) (s n) (a n) (b n))
    (l : Tendsto a atTop (𝓝 x)) (t : Tendsto b atTop (𝓝 y))
    (w : Tendsto s atTop (𝓝 i)) (z : Tendsto d atTop (𝓝 0)) :
    x i = 0 ∧ y i = 1 ∧ f y = f x ∧ Joined f x y := by
  have la := continuous_limit c p (fun n => (h n).start) l
  have tb := continuous_limit c q (fun n => (h n).finish) t
  have g : ∀ᶠ n in atTop, s n = i :=
    w.eventually (isOpen_discrete {i} |>.mem_nhds (Set.mem_singleton _))
  have e := dist_le_zero.mp (le_of_tendsto_of_tendsto (tb.dist la) z
    (Eventually.of_forall (fun n => (h n).close)))
  refine ⟨?_,?_,e,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp l i)
      tendsto_const_nhds (g.mono fun n hn => hn ▸ (h n).first)
  · apply le_antisymm (q i).2
    have m := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=(1:ℝ))).sub z)
      (tendsto_pi_nhds.mp t i) (g.mono fun n hn => by simpa [hn] using (h n).last)
    simpa using m
  intro u hu
  obtain ⟨n,j,v,r,b⟩ := ((z.eventually (gt_mem_nhds (half_pos hu))).and
    ((Metric.tendsto_nhds.mp l _ hu).and ((Metric.tendsto_nhds.mp t _ hu).and
    (Metric.tendsto_nhds.mp la _ (half_pos hu))))).exists
  exact (h n).enlarge hu p q e j v r b

theorem endpoints (d : k < r) (c : ContinuousOn f (unitBox r))
    (b : ∀ x, Cube x → Cube (f x)) :
    ∃ (i : Fin r) (x y : Vec r), Cube x ∧ Cube y ∧
      x i = 0 ∧ y i = 1 ∧ f y = f x ∧ Joined f x y := by
  let u (n : ℕ) := 1/((n:ℝ)+1)
  choose s a g h using fun n => approximate d c b (by unfold u; positivity : 0 < u n)
  let t (n : ℕ) := (s n,a n,g n)
  have lim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have S := (Set.finite_univ (α:=Fin r)).isCompact.prod ((box_compact r).prod (box_compact r))
  have T (n) : t n ∈ Set.univ ×ˢ (unitBox r ×ˢ unitBox r) :=
    ⟨trivial,(h n).start,(h n).finish⟩
  obtain ⟨⟨i,x,y⟩,⟨_,p,q⟩,φ,w,z⟩ := S.tendsto_subseq T
  exact ⟨i,x,y,p,q,endpoints_of_limit c p q (fun n => h (φ n))
    z.snd_nhds.fst_nhds z.snd_nhds.snd_nhds z.fst_nhds (lim.comp w.tendsto_atTop)⟩

end
end Channel.Crossing
