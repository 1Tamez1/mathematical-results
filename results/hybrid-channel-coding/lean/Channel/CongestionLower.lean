import Channel.ProjectionLoad

/-! Covering the complementary target coordinates gives both lower bounds
by using projected dimensions zero and h. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n h j l k r M : ℕ} {R : ℝ}

def first (j l : ℕ) (u : Vec (j+l)) : Vec j := fun i => u (i.castAdd l)
def patch (z : Vec j) (b : Fin l → Fin (⌊R⌋₊+1)) : Vec (j+l) :=
  Fin.addCases z (fun i => (b i).val)

lemma fill_ball {z : Vec j} {u : Vec (j+l)} (v : u ∈ side R (j+l))
    (p : dist (first j l u) z ≤ 1) :
    ∃ b : Fin l → Fin (⌊R⌋₊+1), dist u (patch (R:=R) z b) ≤ 1 := by
  let b : Fin l → Fin (⌊R⌋₊+1) := fun i =>
    ⟨⌊u (Fin.natAdd j i)⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (v.2 _))⟩
  refine ⟨b,(within_dist zero_le_one).mp ?_⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [patch,Fin.addCases_left]
    exact (within_dist zero_le_one).mpr p i
  | right i =>
    rw [patch,Fin.addCases_right]
    change u (Fin.natAdd j i) ≤ (⌊u (Fin.natAdd j i)⌋₊:ℝ) + 1 ∧
      (⌊u (Fin.natAdd j i)⌋₊:ℝ) ≤ u (Fin.natAdd j i) + 1
    exact ⟨(Nat.lt_floor_add_one _).le,(Nat.floor_le (v.1 _)).trans (le_add_of_nonneg_right zero_le_one)⟩

lemma cover_rest {f : Vec r → Vec (j+l)}
    (rng : Set.MapsTo f (skeleton n r h) (side R (j+l))) (load : Load n h f M) (z : Vec j) :
    (touched n h (first j l ∘ f) z).card ≤ (⌊R⌋₊+1)^l * M := by
  let T := fun b : Fin l → Fin (⌊R⌋₊+1) => touched n h f (patch (R:=R) z b)
  have incl : touched n h (first j l ∘ f) z ⊆ univ.biUnion T := by
    intro a v
    obtain ⟨u,x,q,w⟩ := (mem_filter.mp v).2
    obtain ⟨b,e⟩ := fill_ball (rng (show x ∈ skeleton n r h from ⟨a,u,q⟩)) w
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,u,x,q,e⟩⟩
  refine ((card_le_card incl).trans card_biUnion_le).trans ?_
  exact (sum_le_sum (s:=univ) (f:=fun i => (T i).card) (g:=fun _ => M)
    (fun _ _ => load _)).trans_eq (by simp)

def lowerConst (r k j : ℕ) := projectCost r j * 2^(k-j)

lemma projected_bound (pn : 0 < n) (pR : 1 ≤ R) (hr : h ≤ r) (jh : j ≤ h)
    (jk : j ≤ k) (p : Possible n r h k R M) :
    (n:ℝ)^(r-j)/R^(k-j) ≤ lowerConst r k j * M := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le jk
  obtain ⟨f,c,rng,u⟩ := p
  have v : ContinuousOn (first j l ∘ f) (skeleton n r h) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mp c (i.castAdd l)
  have w : Set.MapsTo (first j l ∘ f) (skeleton n r h) (side R j) :=
    fun _ e => ⟨fun i => (rng e).1 (i.castAdd l),fun i => (rng e).2 (i.castAdd l)⟩
  have pos := zero_lt_one.trans_le pR
  obtain ⟨z,d⟩ := projected pn jh hr pos v w
  have q : ((touched n h (first j l ∘ f) z).card:ℝ) ≤ ((⌊R⌋₊:ℝ)+1)^l * M :=
    by exact_mod_cast cover_rest rng u z
  have y : (⌊R⌋₊:ℝ)+1 ≤ 2*R := by linarith [Nat.floor_le pos.le]
  have pc : 0 ≤ projectCost r j := by unfold projectCost; positivity
  rw [lowerConst,add_tsub_cancel_left,div_le_iff₀ (by positivity)]
  exact d.trans ((mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) y l) (by positivity))) pc).trans_eq
      (by rw [mul_pow]; ring))

def target (n r h k : ℕ) (R : ℝ) :=
  max (max 1 ((n:ℝ)^r / R^k)) ((n:ℝ)^(r-h)/R^(k-h))

def lowerLoss (r h k : ℕ) := max (max 1 (lowerConst r k 0)) (lowerConst r k h)

theorem lower (pn : 0 < n) (pR : 1 ≤ R) (hr : h ≤ r) (hk : h ≤ k)
    (p : Possible n r h k R M) :
    target n r h k R ≤ lowerLoss r h k * M := by
  have v := projected_bound pn pR hr (Nat.zero_le h) (Nat.zero_le k) p
  simp only [Nat.sub_zero] at v
  have pos := zero_lt_one.trans_le pR
  have one : (1:ℝ) ≤ M := by
    have a : 0 < M := by
      by_contra! h
      rw [show M = 0 by omega,Nat.cast_zero,mul_zero] at v
      exact (by positivity : 0 < (n:ℝ)^r / R^k).not_ge v
    exact_mod_cast a
  rw [target,lowerLoss]
  refine max_le (max_le ?_ ?_) ?_
  · exact one_le_mul_of_one_le_of_one_le ((le_max_left _ _).trans (le_max_left _ _)) one
  · exact v.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  exact (projected_bound pn pR hr le_rfl hk p).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end
end Channel.Skeleton

