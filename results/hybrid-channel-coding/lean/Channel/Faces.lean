import Channel.Problem

/-! Elementary closed faces, their dimension, and the geometric problem
on the actual subset of Euclidean space with its maximum metric. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r n k h : ℕ} {R : ℝ} {a b : Box n r} {x : Vec r}

def axis : {r : ℕ} → Box n r → Fin r → PathCell n
  | 0, _, i => Fin.elim0 i
  | _+1, (a,b), i => Fin.cases b (axis a) i

def low (c : PathCell n) := (atLeft c).val
def high (c : PathCell n) := low c + (line n).dim c

lemma high_le (c : PathCell n) : high c ≤ n := by
  rcases c with v|v
  · exact Nat.le_of_lt_succ v.isLt
  exact v.isLt

lemma short (c : PathCell n) : high c ≤ low c + 1 :=
  Nat.add_le_add_left (line_depth n c) _

lemma coord_left (a : Box n r) (i : Fin r) : coord (left a) i = atLeft (axis a i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rcases a with ⟨a,b⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih a i

lemma axis_ext (e : ∀ i, axis a i = axis b i) : a = b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases a with ⟨a,c⟩
    rcases b with ⟨b,d⟩
    exact Prod.ext (ih fun i => e i.succ) (e 0)

lemma dimension (a : Box n r) :
    (grid n r).dim a = ∑ i, (line n).dim (axis a i) := by
  induction r with
  | zero => simp [grid,point]
  | succ r ih =>
    rcases a with ⟨a,b⟩
    rw [Fin.sum_univ_succ]
    exact (congrArg (· + (line n).dim b) (ih a)).trans (Nat.add_comm _ _)

def side (R : ℝ) (r : ℕ) := Set.Icc (0 : Vec r) (fun _ => R)

def face (a : Box n r) : Set (Vec r) :=
  Set.Icc (fun i => (low (axis a i) : ℝ)) (fun i => (high (axis a i) : ℝ))

def skeleton (n r h : ℕ) : Set (Vec r) :=
  {x | ∃ a : Box n r, (grid n r).dim a = h ∧ x ∈ face a}

def touched (n h : ℕ) (f : Vec r → Vec k) (z : Vec k) : Finset (Box n r) :=
  univ.filter (fun a => (grid n r).dim a = h ∧ ∃ x ∈ face a, dist (f x) z ≤ 1)

def Load (n h : ℕ) (f : Vec r → Vec k) (M : ℕ) : Prop :=
  ∀ z, (touched n h f z).card ≤ M

def Possible (n r h k : ℕ) (R : ℝ) (M : ℕ) : Prop :=
  ∃ f : Vec r → Vec k, ContinuousOn f (skeleton n r h) ∧
    Set.MapsTo f (skeleton n r h) (side R k) ∧ Load n h f M

def congestion (n r h k : ℕ) (R : ℝ) : ℕ :=
  sInf {M | Possible n r h k R M}

lemma in_face : x ∈ face a ↔
    ∀ i, (low (axis a i) : ℝ) ≤ x i ∧ x i ≤ (high (axis a i) : ℝ) :=
  ⟨fun p i => ⟨p.1 i,p.2 i⟩,fun p => ⟨fun i => (p i).1,fun i => (p i).2⟩⟩

lemma face_tail {a : Box n r} {b : PathCell n} {x : Vec (r+1)} :
    x ∈ face (n:=n) (r:=r+1) (a,b) ↔
    ((low b:ℝ) ≤ x 0 ∧ x 0 ≤ (high b:ℝ)) ∧ (fun i : Fin r => x i.succ) ∈ face a := by
  rw [in_face,Fin.forall_fin_succ,in_face]
  rfl

lemma face_side (a : Box n r) : face a ⊆ side n r := by
  intro x u
  exact ⟨fun i => (Nat.cast_nonneg _).trans (u.1 i),
    fun i => (u.2 i).trans (Nat.cast_le.mpr (high_le (axis a i)))⟩

lemma skeleton_side (n r h : ℕ) : skeleton n r h ⊆ side n r := by
  rintro x ⟨a,_,u⟩
  exact face_side a u

lemma compact_skeleton (n r h : ℕ) : IsCompact (skeleton n r h) := by
  have eq : skeleton n r h =
      ⋃ a ∈ univ.filter (fun a : Box n r => (grid n r).dim a = h), face a := by
    ext x
    simp [skeleton]
  rw [eq]
  exact isCompact_biUnion _ fun _ _ => isCompact_Icc

lemma enlarge_axis (pn : 0 < n) {c : PathCell n} (u : (line n).dim c = 0) :
    ∃ d : PathCell n, (line n).dim d = 1 ∧ low d ≤ low c ∧ high c ≤ high d := by
  rcases c with v|v
  · by_cases w : v.val < n
    · exact ⟨link ⟨v.val,w⟩,rfl,le_rfl, Nat.le_succ _⟩
    refine ⟨link ⟨n-1,by omega⟩,rfl,?_,?_⟩
    · show n-1 ≤ v.val
      omega
    show v.val + 0 ≤ n-1+1
    omega
  contradiction

lemma enlarge_once (pn : 0 < n) (u : (grid n r).dim a < r) :
    ∃ b : Box n r, (grid n r).dim b = (grid n r).dim a + 1 ∧ face a ⊆ face b := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases a with ⟨a,c⟩
    change (grid n r).dim a + (line n).dim c < r+1 at u
    by_cases v : (grid n r).dim a < r
    · obtain ⟨b,e,s⟩ := ih v
      refine ⟨(b,c),?_,fun x hx => face_tail.mpr ⟨(face_tail.mp hx).1,s (face_tail.mp hx).2⟩⟩
      change (grid n r).dim b + (line n).dim c = (grid n r).dim a + (line n).dim c + 1
      omega
    have q : (line n).dim c = 0 := by omega
    obtain ⟨d,e,g,j⟩ := enlarge_axis pn q
    refine ⟨(a,d),?_,?_⟩
    · change (grid n r).dim a + (line n).dim d = (grid n r).dim a + (line n).dim c + 1
      omega
    intro x hx
    obtain ⟨⟨w,z⟩,t⟩ := face_tail.mp hx
    exact face_tail.mpr ⟨⟨(Nat.cast_le.mpr g).trans w,z.trans (Nat.cast_le.mpr j)⟩,t⟩

lemma enlarge {a : Box n r} (pn : 0 < n) (u : (grid n r).dim a ≤ h) (w : h ≤ r) :
    ∃ b : Box n r, (grid n r).dim b = h ∧ face a ⊆ face b := by
  rcases u.eq_or_lt with e|e
  · exact ⟨a,e,Set.Subset.rfl⟩
  obtain ⟨b,d,t⟩ := enlarge_once pn (e.trans_le w)
  obtain ⟨c,v,g⟩ := enlarge (a:=b) pn (by omega) w
  exact ⟨c,v,t.trans g⟩
termination_by h - (grid n r).dim a
decreasing_by omega

lemma share_left (u : x ∈ face a) (v : x ∈ face b) : Close 1 (left a) (left b) := by
  apply (close_iff _ _).mpr
  intro i
  rw [coord_left,coord_left]
  have p := ((u.1 i).trans (v.2 i)).trans (Nat.cast_le.mpr (short (axis b i)))
  have q := ((v.1 i).trans (u.2 i)).trans (Nat.cast_le.mpr (short (axis a i)))
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp p,Nat.cast_le (α:=ℝ) |>.mp q⟩

end
end Channel.Skeleton

