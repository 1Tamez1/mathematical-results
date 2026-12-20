import Channel.EncoderBoxes
import Channel.Uniform
import Presentation.SlotProjection

/-! The exact labels floor(2f/δ) from Section 5. A color is used only
to sort the good candidates for counting. It does not modify the code
or its message alphabet. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r m k M : ℕ} {a L ε δ p : ℝ}

def quant (s : ℝ) {y : Vector k} (h : Cube y) : Point ⌊s⌋₊ k :=
  pack fun i => ⟨⌊y i * s⌋₊,by
    rcases le_total 0 s with z|z
    · exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_left z (h i).2))
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (h i).1 z)]
    omega⟩

lemma quant_edges {s : ℝ} (t : 0 ≤ s) {y : Vector k} (h : Cube y) (i : Fin k) :
    ((coord (quant s h) i).val:ℝ) ≤ y i * s ∧
    y i * s < ((coord (quant s h) i).val:ℝ) + 1 := by
  rw [quant,coord_pack]
  exact ⟨Nat.floor_le (mul_nonneg (h i).1 t),Nat.lt_floor_add_one _⟩

lemma quant_step {s : ℝ} (t : 0 ≤ s) {x y : Vector k} (h : Cube x) (q : Cube y)
    (b : Within a x y) (u : a * s ≤ 1) : Close 1 (quant s h) (quant s q) := by
  apply (close_iff _ _).mpr
  intro i
  have v := mul_le_mul_of_nonneg_right (b i).1 t
  have w := mul_le_mul_of_nonneg_right (b i).2 t
  constructor
  · apply Nat.le_of_lt_succ
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_succ,Nat.cast_succ]
    linarith [(quant_edges t h i).1,(quant_edges t q i).2]
  apply Nat.le_of_lt_succ
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_succ,Nat.cast_succ]
  linarith [(quant_edges t h i).2,(quant_edges t q i).1]

lemma quant_match (d : 0 < δ) {x y : Vector k} (h : Cube x) (q : Cube y)
    (u : quant (2/δ) h = quant (2/δ) q) : Within δ x y := by
  intro i
  have t : 0 < 2/δ := by positivity
  have v := quant_edges t.le h i
  have b := quant_edges t.le q i
  rw [u] at v
  constructor <;> apply le_of_mul_le_mul_right _ t <;>
    rw [add_mul,mul_div_cancel₀ _ d.ne'] <;> linarith

abbrev Color (k : ℕ) := Fin k → Fin (k+k+1)

def color (x : Point m k) : Color k :=
  fun i => ⟨(coord x i).val % (k+k+1),Nat.mod_lt _ (by omega)⟩

lemma color_inj {x y : Point m k} (e : color x = color y) (v : Close (k+k) x y) :
    x = y := by
  apply coord_inj
  funext i
  have u := (close_iff x y).mp v i
  have g : (coord x i).val % (k+k+1) = (coord y i).val % (k+k+1) :=
    congrArg Fin.val (congrFun e i)
  apply Fin.ext
  exact mod_close g (by unfold Gap at u; omega) (by unfold Gap at u; omega)

def labels (C : RealCode r k M L) (n : ℕ) (δ : ℝ) (x : Point n r) :=
  quant (2/δ) (C.bounded (sample_cube x))

def colors (M k : ℕ) := Fintype.card (Fin M × Color k)
lemma colors_eq (M k : ℕ) : colors M k = M*(k+k+1)^k := by simp [colors,Color]

theorem colored_encoder (C : RealCode r k M L) (v : C.Reliable n ε δ p)
    (d : 0 < δ) (f : 4*L/δ ≤ (n+1:ℕ)) (l : 1 ≤ L) :
    ∃ A : Encoder n r ⌊2/δ⌋₊ k (radius ε n) (colors M k),
      A.send = labels C n δ ∧ fraction n r A.bad.card ≤ p := by
  obtain ⟨E,t,g⟩ := v
  let msg (x : Point n r) :=
    Fintype.equivFin (Fin M × Color k) (C.digital (sample x),color (labels C n δ x))
  refine ⟨⟨labels C n δ,msg,E,?_,?_⟩,rfl,t⟩
  · intro x y z
    apply quant_step (by positivity) _ _
      (C.lip (sample_cube x) (sample_cube y) (by positivity) (sample_step z))
    rw [← mul_div_assoc L 1,mul_one,div_mul_div_comm,div_le_iff₀ (by positivity),one_mul]
    rw [div_le_iff₀ d] at f
    nlinarith
  intro x y hx hy e w
  have j := (Fintype.equivFin (Fin M × Color k)).injective e
  have a : C.digital (sample x) = C.digital (sample y) := congrArg Prod.fst j
  have b : labels C n δ x = labels C n δ y := color_inj (congrArg Prod.snd j) w
  have z := g x hx _ (quant_match d (C.bounded (sample_cube x)) (C.bounded (sample_cube y)) b)
  rw [a] at z
  exact sample_close (z.triangle (g y hy _ (Within.self _ d.le)))

end
end Channel.Overlap
