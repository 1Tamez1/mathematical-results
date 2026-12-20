import Channel.SeedLayout

/-! Distinct phases for all seed and column pairs. A discarded seed uses
at least k of the d possible incidents with walls. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Ray Finset
open scoped Classical
noncomputable section

variable {d m n k P b : ℕ} {L ε δ : ℝ}

def step (n d T : ℕ) := margin n T / (2 * ((n+1:ℕ):ℝ)^d)

lemma step_spec (u : 0 < n) (d : ℕ) {T : ℕ} (a : 0 < T) :
    0 < step n d T ∧ step n d T ≤ 1 ∧ step n d T * (2 * ((n+1:ℕ):ℝ)^d) = margin n T := by
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast a
  have w : Ray.width T ≤ 1 := (div_le_one (by positivity : 0 < 8*(T:ℝ))).mpr (by linarith)
  have f : margin n T ≤ 1 := (div_le_one (by positivity : (0:ℝ)<n)).mpr (w.trans (by exact_mod_cast u))
  have g : 1 ≤ ((n+1:ℕ):ℝ)^d := one_le_pow₀ (by simp)
  have y : 0 < 2 * ((n+1:ℕ):ℝ)^d := by positivity
  unfold step
  exact ⟨by unfold margin Ray.width; positivity,(div_le_one y).mpr (by linarith),
    div_mul_cancel₀ _ y.ne'⟩

def shift (i : Fin P) (j : Fin k) := phase (radix P k (i,j))

variable [Nonempty (Fin d)]

def safe (n d P k : ℕ) [Nonempty (Fin d)] (i : Fin P) (j : Fin k) : Set (Vec d) :=
  {x | margin n (P*k) ≤ height n (shift i j) x}

def dropped (n d P k : ℕ) [Nonempty (Fin d)] (i : Fin P) : Set (Vec d) :=
  (⋃ j : Fin k, safe n d P k i j)ᶜ

lemma safe_meas (u : 0 < n) (i : Fin P) (j : Fin k) :
    MeasurableSet (safe n d P k i j) :=
  measurableSet_le measurable_const (height_continuous u _).measurable

lemma dropped_bound (u : 0 < n) (x : Vec d) (P k : ℕ) :
    (univ.filter (fun i : Fin P => x ∈ dropped n d P k i)).card * k ≤ d := by
  let S := univ.filter (fun i : Fin P => x ∈ dropped n d P k i)
  let W := univ.filter (fun j : Fin (P*k) => height n (phase j) x ≤ margin n (P*k))
  have a : Set.MapsTo (radix P k) (↑(S ×ˢ (univ : Finset (Fin k)))) (↑W) := by
    rintro ⟨i,j⟩ h
    have e : x ∈ dropped n d P k i := (mem_filter.mp (mem_product.mp h).1).2
    have z : ¬ margin n (P*k) ≤ height n (shift i j) x :=
      fun g => e (Set.mem_iUnion.mpr ⟨j,g⟩)
    exact mem_filter.mpr ⟨mem_univ _,(lt_of_not_ge z).le⟩
  have t := (card_le_card_of_injOn _ a (radix P k).injective.injOn).trans (seed_count u x (P*k))
  rw [card_product,card_univ,Fintype.card_fin] at t
  exact t

/-- Borel device family with a prescribed number of seed values. -/
def Family (r k P M b : ℕ) (L ε δ : ℝ) :=
  ∃ (F : Fin P → RealCode r k M L) (E : Fin P → Set (Vec r)),
    (∀ i, Legal (F i)) ∧ (∀ i, MeasurableSet (E i)) ∧
    (∀ i x, Cube x → x ∉ E i → (F i).Good ε δ x) ∧
    ∀ x, Cube x → (univ.filter (fun i => x ∈ E i)).card ≤ b

lemma schedule (d m k P b : ℕ) [Nonempty (Fin d)]
    (a : 0 < P) (o : 0 < k) (f : d < (b+1)*k)
    (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (v : δ ≤ step (levels ε) d (P*k)*ε/4) :
    Family (d+(m+1)) k P (k*Digital.count m ε) b L ε δ := by
  let n := levels ε
  obtain ⟨h,g,_⟩ := levels_bounds u e
  haveI : Nonempty (Fin k) := ⟨⟨0,o⟩⟩
  obtain ⟨y,z,q⟩ := step_spec h d (Nat.mul_pos a o)
  obtain ⟨t,r,w,j⟩ := Digital.labels m u
  have sel (i : Fin P) : ∃ pick : Vec d → Fin k, Measurable pick ∧
      ∀ x, x ∉ dropped n d P k i → x ∈ safe n d P k i (pick x) := by
    obtain ⟨s,c,m⟩ := Query.label_exists (safe n d P k i) (safe_meas h i)
    exact ⟨(Fintype.equivFin (Fin k)).symm ∘ s,
      (show Measurable (Fintype.equivFin (Fin k)).symm from Measurable.of_discrete).comp c,
      fun x b => m x (Set.mem_iUnion.mp (not_not.mp b))⟩
  choose pick c mbr using sel
  refine ⟨fun i => device n (shift i) y.le z h l (pick i) t r,
    fun i => head d m ⁻¹' dropped n d P k i,fun i => device_legal (c i) w,
    fun i => head_meas d m (MeasurableSet.iUnion (safe_meas h i)).compl,?_,?_⟩
  · intro i x hx he
    apply device_good g e y v (fun _ => phase_bounds _) j hx
    rw [q]
    exact mbr i _ he
  intro x _
  by_contra! p
  exact f.not_ge ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt p)).trans
    (dropped_bound h (head d m x) P k))

end
end Channel.Seed
