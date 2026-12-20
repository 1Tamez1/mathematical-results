import Presentation.BoxRates

/-! Coordinates on the real unit cube, and an explicit finite source
law given by the uniform distribution on the points sample x. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

def coord : {r : ℕ} → Point n r → Fin r → Fin (n+1)
  | 0, _, i => Fin.elim0 i
  | _+1, (x,z), i => Fin.cases z (coord x) i

def pack : {r : ℕ} → (Fin r → Fin (n+1)) → Point n r
  | 0, _ => ()
  | _+1, f => (pack (fun i => f i.succ), f 0)

lemma coord_pack (x : Fin r → Fin (n+1)) (i : Fin r) : coord (pack x) i = x i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp [pack,coord]
    | succ i =>
      simpa [pack,coord] using ih (fun i => x i.succ) i

lemma close_iff (x y : Point n r) : Close d x y ↔ ∀ i, Gap d (coord x i) (coord y i) := by
  induction r with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ r ih =>
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    rw [Close,ih]
    simp only [Fin.forall_fin_succ,coord,Fin.cases_zero,Fin.cases_succ]
    exact and_comm

abbrev Vector (r : ℕ) := Fin r → ℝ

def Cube (x : Vector r) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Within (a : ℝ) (x y : Vector r) :=
  ∀ i, x i ≤ y i + a ∧ y i ≤ x i + a

lemma Within.triangle {x y z : Vector r} {b : ℝ}
    (h : Within a x z) (u : Within b y z) : Within (a+b) x y := by
  intro i
  constructor <;> linarith [(h i).1,(h i).2,(u i).1,(u i).2]

lemma Within.self (x : Vector r) (ha : 0 ≤ a) : Within a x x :=
  fun _ => ⟨le_add_of_nonneg_right ha,le_add_of_nonneg_right ha⟩

def sample (x : Point n r) : Vector r := fun i =>
  ((coord x i).val:ℝ) / (n+1:ℕ)

lemma sample_cube (x : Point n r) : Cube (sample x) := by
  intro i
  unfold sample
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (coord x i).isLt.le

lemma sample_step {x y : Point n r} (w : Close 1 x y) :
    Within (1/(n+1:ℕ)) (sample x) (sample y) := by
  intro i
  unfold sample
  have t := (close_iff _ _).mp w i
  rw [← add_div,← add_div]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast t.1) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast t.2) (by positivity)⟩

lemma sample_close {x y : Point n r} (w : Within a (sample x) (sample y)) :
    Close ⌊a * (n+1:ℕ)⌋₊ x y := by
  apply (close_iff _ _).mpr
  intro i
  obtain ⟨u,v⟩ := w i
  have c : 0 < ((n+1:ℕ):ℝ) := by positivity
  unfold sample at u v
  rw [div_le_iff₀ c,add_mul,div_mul_cancel₀ _ c.ne'] at u v
  have t := Nat.lt_floor_add_one (a * (n+1:ℕ))
  constructor
  · apply Nat.le_of_lt_succ
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_succ,Nat.cast_add]
    linarith
  apply Nat.le_of_lt_succ
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_succ,Nat.cast_add]
  linarith

end
end Presentation.Mesh
