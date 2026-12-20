import Channel.ScalarGain
import Channel.ScalarParse

/-! A Borel scalar code, including at zero noise. The observation table
uses a fixed positive mesh even when the allowed noise is zero. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d n P : ℕ} {a δ K ε : ℝ} {ω : ℝ → ℝ}

def tag (n : ℕ) (a D : ℝ) (x : Vec (d+1)) : Fin (symbols D) :=
  ⟨serial n a x % symbols D,Nat.mod_lt _ (symbols_pos _)⟩

lemma tag_borel (d n : ℕ) (a D : ℝ) : Measurable (tag (d:=d) n a D) :=
  from_signature (serial_meas d n a)
    (fun _ _ h => Fin.ext (congrArg (· % symbols D) h))

def agrees (n : ℕ) (a δ K : ℝ) (i : Fin (symbols (δ*K))) (q : Fin 1 → ℤ)
    (x : Vec (d+1)) :=
  Cube x ∧ tag n a (δ*K) x = i ∧ ∃ y : Vec 1,
    level n a x / K ≤ y 0 + δ ∧ y 0 ≤ level n a x / K + δ ∧ reading (1/(4*K)) y = q

def restore (d n : ℕ) (a δ K : ℝ) (i : Fin (symbols (δ*K))) (q : Fin 1 → ℤ) :
    Vec (d+1) :=
  if h : ∃ x, agrees (d:=d) n a δ K i q x then Classical.choose h else 0

lemma decode (z : 0 < n) (g : 1 ≤ n*ε) (v : 0 ≤ a) (h : a < 1)
    (f : 0 < K) {x : Vec (d+1)} (u : Cube x) {y : Vec 1}
    (l : level n a x / K ≤ y 0 + δ) (r : y 0 ≤ level n a x / K + δ) :
    Within ε x (restore d n a δ K (tag n a (δ*K) x) (reading (1/(4*K)) y)) := by
  have w : ∃ t, agrees (d:=d) n a δ K (tag n a (δ*K) x) (reading (1/(4*K)) y) t :=
    ⟨x,u,rfl,y,l,r,rfl⟩
  obtain ⟨b,e,y',l',r',i⟩ := Classical.choose_spec w
  rw [restore,dif_pos w]
  exact parse z g v h u b (congrArg Fin.val e.symm)
    (reading_step f l r' i.symm) (reading_step f l' r i)

variable [Nonempty (Fin d)]

def device (s : Shape ω) (z : 0 < n) (p : 0 < P) (j : Fin P) (δ : ℝ) :
    Code (d+1) (symbols (δ * gain n d P ω)) ω where
  analog := extend ω (stable n d P (phase j))
    (fun x => level n (phase j) x / gain n d P ω)
  digital := tag n (phase j) (δ * gain n d P ω)
  decode i y := restore d n (phase j) δ (gain n d P ω) i (reading (1/(4*gain n d P ω)) y)
  bounded := fun _ h => (fits s z p j).limit s h
  control := (fits s z p j).control s
  tag := tag_borel _ _ _ _
  table := table_borel _ (restore _ _ _ _ _)

lemma success (s : Shape ω) (z : 0 < n) (p : 0 < P) (j : Fin P)
    (g : 1 ≤ n*ε) {x : Vec (d+1)} (u : Cube x)
    (b : margin n P < height n (phase j) (sub x)) :
    (device s z p j δ).Good ε δ x := by
  intro y w
  obtain ⟨v,h⟩ := phase_bounds j
  have t := (fits (d:=d) s z p j).agrees s (x:=x) ⟨u,b⟩ 0
  have e := w 0
  simp only [device,t] at e
  exact decode z g v (h.trans (by norm_num)) (gain_pos s z p d) u e.1 e.2

lemma trouble (z : 0 < n) (d : ℕ) [Nonempty (Fin d)] (j : Fin P) :
    MeasurableSet {x : Vec (d+1) | height n (phase j) (sub x) ≤ margin n P} := by
  have t : Measurable (sub (d:=d)) := measurable_pi_lambda _ fun i => measurable_pi_apply i.succ
  exact measurableSet_le ((height_continuous z _).measurable.comp t) measurable_const

end
end Channel.Modulus.Seeded
