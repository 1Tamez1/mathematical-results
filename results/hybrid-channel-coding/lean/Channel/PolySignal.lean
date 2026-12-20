import Channel.Evaluation
import Channel.BlendPhase

/-! Integer channel levels for the evaluation construction. The width
separating coarse bins depends linearly on the digit base. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {B s k t m n S : ℕ} {σ L δ ε p : ℝ} {x y : Vec (k+m)}

def coeff (k s : ℕ) := 1 + ∑ i ∈ range s, k^i
def width (k s B : ℕ) := coeff k s * B
def amp (k s B : ℕ) (σ : ℝ) := σ * width k s B

lemma coeff_pos (k s : ℕ) : 0 < coeff k s := by unfold coeff; positivity

lemma width_pos (k s : ℕ) (b : 0 < B) : 0 < width k s B :=
  Nat.mul_pos (coeff_pos _ _) b

lemma amp_ge (k s : ℕ) (b : 0 < B) (d : 0 < σ) : σ ≤ amp k s B σ :=
  le_mul_of_one_le_right d.le (by exact_mod_cast width_pos k s b)

lemma small (s : ℕ) (l : Fin k) (t : ℕ) (b : 0 < B) :
    sample B s t (l.val+1) < width k s B := by
  calc
    _ ≤ ∑ i ∈ range s, B * k^i := sum_le_sum (fun i _ =>
      Nat.mul_le_mul (Nat.mod_lt _ b).le (Nat.pow_le_pow_left l.isLt i))
    _ < _ := by
      rw [← mul_sum,width,coeff,add_mul,one_mul,mul_comm B]
      omega

def word (n B s : ℕ) (l : Fin k) (q : Fin (k+m) → ℕ) :=
  width k s B * q (l.castAdd m) + sample B s (tailNumber n k q) (l.val+1)

def level (n B s : ℕ) (σ : ℝ) (l : Fin k) (q : Fin (k+m) → ℕ) :=
  σ * word n B s l q

lemma band (n s : ℕ) (b : 0 < B) (d : 0 < σ) (l : Fin k) (q : Fin (k+m) → ℕ) :
    amp k s B σ * q (l.castAdd m) ≤ level n B s σ l q ∧
    level n B s σ l q ≤ amp k s B σ * ((q (l.castAdd m):ℝ)+1) := by
  have t : word n B s l q < width k s B * (q (l.castAdd m)+1) := by
    rw [word,Nat.mul_succ]
    exact Nat.add_lt_add_left (small s l _ b) _
  rw [level,amp,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast (show
    width k s B * q (l.castAdd m) ≤ word n B s l q from Nat.le_add_right _ _)) d.le,
    mul_le_mul_of_nonneg_left (by exact_mod_cast t.le) d.le⟩

lemma separate {r : ℕ} {q v : Fin r → ℕ} (u : q ≠ v) :
    1 ≤ ∑ i, Blend.gap (q i) (v i) := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp u
  refine le_trans ?_ (single_le_sum (f:=fun i => Blend.gap (q i) (v i))
    (fun _ _ => abs_nonneg _) (mem_univ i))
  rcases lt_or_gt_of_ne e with t|t
  · have g : (q i:ℝ)+1 ≤ v i := by exact_mod_cast t
    exact le_trans (by linarith) (neg_le_abs _)
  have g : (v i:ℝ)+1 ≤ q i := by exact_mod_cast t
  exact le_trans (by linarith) (le_abs_self _)

lemma movement (n s : ℕ) (b : 0 < B) (d : 0 < σ) (l : Fin k) (q v : Fin (k+m) → ℕ) :
    level n B s σ l q ≤ level n B s σ l v +
      2 * amp k s B σ * ∑ i, Blend.gap (q i) (v i) := by
  have h := d.trans_le (amp_ge k s b d)
  by_cases e : q = v
  · subst v
    simp [Blend.gap]
  have z : (q (l.castAdd m):ℝ) - v (l.castAdd m) ≤
      ∑ i, Blend.gap (q i) (v i) :=
    (le_abs_self _).trans (single_le_sum (f:=fun i => Blend.gap (q i) (v i))
      (fun _ _ => abs_nonneg _) (mem_univ (l.castAdd m)))
  have g := mul_le_mul_of_nonneg_left z h.le
  have j := mul_le_mul_of_nonneg_left (separate e) h.le
  linarith [(band n s b d l q).2,(band n s b d l v).1]

def signal (n B s : ℕ) (σ : ℝ) (h : Bank S (k+m)) (x : Vec (k+m)) : Vec k :=
  fun l => Blend.interpolate n h l x (level n B s σ l)

lemma signal_band (n s : ℕ) (b : 0 < B) (d : 0 < σ) (h : Bank S (k+m))
    (x : Vec (k+m)) (l : Fin k) :
    amp k s B σ * coarse n x (l.castAdd m) ≤ signal n B s σ h x l ∧
    signal n B s σ h x l ≤ amp k s B σ * ((coarse n x (l.castAdd m):ℝ)+2) := by
  apply Blend.interval _ _ (Blend.valid _ _ _ _)
  intro z
  have t := band n s b d l (Blend.move (coarse n x) z)
  have u := d.le.trans (amp_ge k s b d)
  refine ⟨(mul_le_mul_of_nonneg_left ?_ u).trans t.1,t.2.trans
    (mul_le_mul_of_nonneg_left ?_ u)⟩
  · exact_mod_cast Nat.le_add_right _ _
  unfold Blend.move
  cases z (l.castAdd m) <;> simp only [Blend.bit,Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;> linarith

end
end Channel.Evaluation
