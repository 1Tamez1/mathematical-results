import Channel.ModSmooth

/-! A legal Borel change of noise scale. No good point is lost. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r M : ℕ} {ω : ℝ → ℝ} {a L t ε δ p : ℝ} {x : Vec r}
  {μ : Measure (Vec r)} {C : Code r M ω}

def clean (C : Code r M ω) (x : Vec r) :=
  ((unitBox r).piecewise C.analog (fun _ => 0) x) 0

lemma clean_at (C : Code r M ω) (v : Cube x) : clean C x = C.analog x 0 := by
  rw [clean,Set.piecewise_eq_of_mem _ _ _ (show x ∈ unitBox r from v)]

lemma clean_borel (s : Shape ω) (C : Code r M ω) : Measurable (clean C) :=
  (measurable_pi_apply 0).comp
    ((C.control.continuous s).measurable_piecewise continuousOn_const (box_measurable r))

def serial (M : ℕ) (a δ : ℝ) :
    (Fin M × Fin (toll a δ)) ≃ Fin (M*toll a δ) := finProdFinEquiv

def tagged (C : Code r M ω) (a δ : ℝ) (x : Vec r) :=
  serial M a δ (C.digital x,residue a δ ⌊clean C x / δ⌋₊)

def retable (C : Code r M ω) (a δ : ℝ) (j : Fin (M*toll a δ)) (i : Fin 1 → ℤ) :=
  let v := (serial M a δ).symm j
  C.decode v.1 (fun _ => (restore a δ v.2 (i 0):ℝ)*δ)

def Smooth.simulate (A : Smooth C L a) (δ : ℝ) :
    RealCode r 1 (M*toll a δ) L where
  analog := A.report
  bounded := fun v => A.bound v
  lip := fun u v p c => A.lip u v p c
  digital := tagged C a δ
  decode i z := retable C a δ i (reading a z)

lemma Smooth.legal (A : Smooth C L a) (s : Shape ω) (δ : ℝ) : Legal (A.simulate δ) := by
  refine ⟨?_,table_borel a (retable C a δ)⟩
  have v : Measurable (residue a δ) := Measurable.of_discrete
  have u : Measurable (serial M a δ) := Measurable.of_discrete
  exact u.comp (C.tag.prodMk (v.comp ((clean_borel s C).div_const δ).nat_floor))

lemma Smooth.good (A : Smooth C L a) (d : 0 < δ) (e : δ ≤ a)
    (v : Cube x) (q : C.Good ε δ x) : (A.simulate δ).Good ε a x := by
  intro z hz
  let i := reading a z 0
  let j := ⌊C.analog x 0/δ⌋₊
  obtain ⟨u,w⟩ := rounded d (C.bounded v 0).1
  have h : consistent a δ (residue a δ j) i j := by
    obtain ⟨l,g⟩ := reading_range (d.trans_le e) z 0
    obtain ⟨p,b⟩ := A.near v 0
    change Within a (A.report x) z at hz
    obtain ⟨y,k⟩ := hz 0
    refine ⟨rfl,?_,?_⟩ <;> unfold i j <;> linarith
  have f := restore_eq d e h
  change Within ε x (retable C a δ (tagged C a δ x) (reading a z))
  simp only [retable,tagged,clean_at C v,Equiv.symm_apply_apply]
  change Within ε x (C.decode _ (fun _ => (restore a δ (residue a δ j) i:ℝ)*δ))
  rw [f]
  apply q
  intro l
  have z0 : l = 0 := Subsingleton.elim _ _
  rw [z0]
  dsimp only [j]
  exact ⟨w.le,u.trans (le_add_of_nonneg_right d.le)⟩

theorem Smooth.passes (A : Smooth C L a) (s : Shape ω) (d : 0 < δ) (e : δ ≤ a)
    (b : Pass C μ ε δ p) : Channel.Pass (A.simulate δ) μ ε a p := by
  obtain ⟨E,v,q,g⟩ := b
  exact ⟨A.legal s δ,E,v,q,fun x u t => A.good d e u (g x u t)⟩

end
end Channel.Modulus

