import Channel.Diagonal
import Channel.Problem

/-! The first two extreme readings pin down the input coordinate.
A third admissible reading can witness an arbitrary Borel relation,
including one with a non-Borel projection. -/
namespace Channel.Failure
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {a ε δ : ℝ} {k r : ℕ}

theorem rectangle (u : 0 < a) (d : 0 < δ) :
    ∃ T : Set (ℝ × ℝ), MeasurableSet T ∧
      (∀ z ∈ T, z.1 ∈ Icc 0 a ∧ z.2 ∈ Icc 0 δ) ∧ ¬ MeasurableSet (Prod.fst '' T) := by
  obtain ⟨D,c,h⟩ := non_borel
  obtain ⟨f,e,b⟩ := embed_small u
  obtain ⟨g,t,v⟩ := embed_small d
  let T := Prod.map f g '' D
  refine ⟨T,(e.prodMap t).measurableSet_image' c.measurableSet,?_,fun m => ?_⟩
  · rintro _ ⟨⟨x,y⟩,_,rfl⟩
    exact ⟨b x,v y⟩
  have E : f ⁻¹' (Prod.fst '' T) = Prod.fst '' D := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨y,z⟩,w,rfl⟩,t⟩
      exact ⟨(y,z),w,e.injective t⟩
    rintro ⟨⟨y,z⟩,w,rfl⟩
    exact ⟨_,⟨(y,z),w,rfl⟩,rfl⟩
  exact h (E ▸ e.measurable m)

def first (p : 0 < r) := (⟨0,p⟩ : Fin r)
def gate (x : Vec r) : ℝ := if h : 1 < r then x ⟨1,h⟩ else 0

def wire (k : ℕ) (p : 0 < r) (x : Vec r) (i : Fin k) : ℝ :=
  if i.val = 0 then x (first p)/2 else if i.val = 1 then
    1 - (x (first p) + gate x)/2 else 0

lemma gate_bounds {x : Vec r} (u : Cube x) : 0 ≤ gate x ∧ gate x ≤ 1 := by
  unfold gate
  split
  · exact u _
  exact ⟨le_rfl,zero_le_one⟩

lemma wire_bounds {x : Vec r} (u : Cube x) (k : ℕ) (p : 0 < r) : Cube (wire k p x) := by
  intro i
  obtain ⟨a,b⟩ := u (first p)
  obtain ⟨t,e⟩ := gate_bounds u
  unfold wire
  split_ifs <;> constructor <;> linarith

lemma wire_diff {x y : Vec r} {w : ℝ} (t : 0 ≤ w) (g : Within w x y) (k : ℕ) (p : 0 < r) :
    Within w (wire k p x) (wire k p y) := by
  have H : gate x ≤ gate y+w ∧ gate y ≤ gate x+w := by
    unfold gate
    split
    · exact g _
    simp [t]
  intro i
  obtain ⟨a,b⟩ := g (first p)
  unfold wire
  split_ifs <;> constructor <;> linarith [H.1,H.2]

def left (h : 3 ≤ k) : Fin k := ⟨0,by omega⟩
def right (h : 3 ≤ k) : Fin k := ⟨1,by omega⟩
def extra (h : 3 ≤ k) : Fin k := ⟨2,by omega⟩

def hit (h : 3 ≤ k) (δ : ℝ) (T : Set (ℝ × ℝ)) : Set (Vec k) :=
  {z | z (left h) + z (right h) = 1+2*δ ∧ (2*(z (left h)-δ),z (extra h)) ∈ T}

lemma hit_meas (h : 3 ≤ k) (δ : ℝ) {T : Set (ℝ × ℝ)} (m : MeasurableSet T) :
    MeasurableSet (hit h δ T) := by
  have a : Measurable (fun z : Vec k => z (left h)) := measurable_pi_apply _
  have b : Measurable (fun z : Vec k => z (right h)) := measurable_pi_apply _
  have c : Measurable (fun z : Vec k => z (extra h)) := measurable_pi_apply _
  exact (measurableSet_eq_fun (a.add b) (measurable_const (a:=1+2*δ))).inter
    ((((a.sub_const δ).const_mul 2).prodMk c) m)

lemma pin (h : 3 ≤ k) (p : 0 < r) {T : Set (ℝ × ℝ)} {x : Vec r} {z : Vec k}
    (b : Cube x) (g : Within δ (wire k p x) z) (v : z ∈ hit h δ T) :
    gate x = 0 ∧ (x (first p),z (extra h)) ∈ T := by
  have u : z (left h) ≤ x (first p)/2+δ := by simpa [left,wire] using (g (left h)).2
  have w : z (right h) ≤ 1-(x (first p)+gate x)/2+δ := by
    simpa [right,wire] using (g (right h)).2
  have t := (gate_bounds b).1
  have q : x (first p) = 2*(z (left h)-δ) := by linarith [v.1]
  exact ⟨by linarith [v.1],q.symm ▸ v.2⟩

lemma reach (h : 3 ≤ k) (p : 0 < r) {T : Set (ℝ × ℝ)} {x : Vec r} {w : ℝ}
    (u : gate x = 0) (v : (x (first p),w) ∈ T) (d : w ∈ Icc 0 δ) :
    ∃ z, Within δ (wire k p x) z ∧ z ∈ hit h δ T := by
  let z (i : Fin k) := wire k p x i + if i.val = 2 then w else δ
  have b : 0 ≤ δ := d.1.trans d.2
  refine ⟨z,fun i => ?_,?_,?_⟩
  · unfold z
    split <;> constructor <;> linarith [d.1,d.2]
  · simp [z,left,right,wire,u]
    ring
  simpa [z,left,extra,wire,show 2*(x (first p)/2)=x (first p) by ring] using v

end
end Channel.Failure
